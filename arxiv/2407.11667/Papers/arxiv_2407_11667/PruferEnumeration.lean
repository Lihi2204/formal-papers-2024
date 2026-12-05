module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.LabeledTree.RootedForestPrufer
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Color Prüfer Enumeration, Multiplicity Vectors, and Series Constants

This module formalizes the combinatorial enumeration of maximal and general tree-type diagrams via
color Prüfer sequences, the fiber-multiplicity sequence enumeration formula, the limiting dense
cumulant expressions for homogeneous and inhomogeneous walk models, the homogeneous triangle-tree
generating polynomial, and the free-energy series critical-coupling convergence and moment
identities under standard Lean axioms.

## Main declarations

- `ColorPruferSymbol`, `ColorPruferSeq`, `colorPruferEquivDecoratedForest`,
  `card_roots_colorPruferEquivDecoratedForest`, `card_parentEdge_colorPruferEquivDecoratedForest`,
  `HeteroColorSymbol`, `HeteroColorPruferSeq`, `HeteroDecoratedRootedForest`,
  `heteroColorPruferEquivForest`, `maxTreeDiagramCount`, `heteroMaxTreeDiagramCount`,
  `mul_maxTreeDiagramCount_eq_card_decoratedForest`,
  `mul_heteroMaxTreeDiagramCount_eq_card_forest`: color Prüfer bijections, root/edge multiplicity
  correspondence, and maximal tree-diagram counts $t_k^{(q)}$ and $t_{r_1,\dots,r_k}$.
- `IsMultCountVec`, `multCountVecs`, `seqMultVec`, `seqsOfMultVec`, `card_seqsOfMultVec_mul_eq`,
  `card_seqsOfMultVec_real`, `card_colorPruferSeq_of_multVec_descFactorial`,
  `card_colorPruferSeq_of_multVec_choose`, `sum_prod_fiber_eq_sum_multVec`: multiplicity count
  vectors and exact sequence enumeration by fiber-cardinality multiplicities.
- `denseWalkCumulantLimitZero`, `denseWalkCumulantLimitOne`,
  `mul_denseWalkCumulantLimitOne_eq_sum_colorPruferSeq`, `denseWalkCumulantLimitOne_const`,
  `denseWalkCumulantLimitOne_one`, `denseWalkCumulantLimitOne_two`, `homogTriangleTreePoly`,
  `homogTriangleTreePoly_eq_factored`, `homogTriangleTreePoly_one`, `homogTriangleTreePoly_two`,
  `printedTrianglePrefactor_ne_homogTriangleTreePoly`: dense cumulant limits $\Phi_k^{(q,1)}$,
  $\Xi_k^{(q,1)}$ and homogeneous triangle-tree polynomial $\Theta_k^{(\mathrm{ii})}(s)$.
- `denseWalkCumulantLimitZero_factored`, `criticalCoupling`,
  `summable_denseFreeEnergyTerm_of_le_criticalCoupling`,
  `summable_denseFreeEnergyTerm_of_lt_criticalCoupling`,
  `not_summable_denseFreeEnergyTerm_of_criticalCoupling_lt`, `sum_pow_card_image_eq_sum_multVec`:
  critical coupling $g_0$, sharp convergence/divergence of the dense free-energy series, and
  Bernoulli moment expansion.

## Source correspondence

Source file: `LTWT-06-26.tex` (`arXiv:2407.11667`):
- `(2.11)`, `(2.27)`, `(7.1)`, `(7.2)`, `(7.5)`, `(7.6)` and Section 7.1: Section 1 below.
- `(2.18)`, `(2.19)`, `(6.4)`, `(7.7)`–`(7.10)` and Lemma 7.1 (Section 7.2): Sections 2–3 below.
- `(2.28)`, `(7.11)`–`(7.14)` (Section 7.3): `homogTriangleTreePoly*` in Section 3 below.
- `(8.9)`, `(8.11)` and critical coupling `g_0` (Sections 8.1–8.2): Section 4 below.

## Formalization notes

- In `(2.18)`, the binomial coefficient is printed with bottom index `\kappa` instead of `u`
  (matching `\Upsilon_{k,u}` in `(7.10)`), and assumes `k ≥ 2` while `k = 1` evaluates to `V_1^q`;
  `denseWalkCumulantLimitOne` sums over `0 ≤ u ≤ k - 1` to unify `k = 1` and `k ≥ 2`.
- In `(2.28)`, combining `Q_\sigma = 6^{k - u}` from `(7.13)` with `t_u^{(3)} = 2^{u - 1} 3^u
  (2u + 1)^{u - 2}` from `(7.14)` yields `\frac{1}{2} 6^k` (`s` at `k = 1` and `18 s^2 + 6 s` at
  `k = 2`), whereas `(2.28)` prints `\frac{1}{3} 6^{u - 1}` (see
  `printedTrianglePrefactor_ne_homogTriangleTreePoly`).
- In `(8.11)`, the product index is `j = 1, \dots, k - 1` with factor `(j!)^{s_j}` (printed as
  `(i!)^{s_j}`).
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open scoped BigOperators

/-! ### 1. Color Prüfer Sequences and Decorated Rooted Forest Bijections -/

/-- The alphabet $\mathfrak{N}_k^{(q)}$ of color Prüfer symbols for $k$ elements of length $q$,
consisting of $k (q - 1)$ directed colored edge labels and a root symbol in $\mathrm{Unit}$. -/
abbrev ColorPruferSymbol (k q : ℕ) : Type := (Fin k × Fin (q - 1)) ⊕ Unit

/-- Color Prüfer sequence $\mathcal{P}_k^{(q)} \in \mathfrak{P}_k^{(q)}$ of length $k - 1$. -/
abbrev ColorPruferSeq (k q : ℕ) : Type := Fin (k - 1) → ColorPruferSymbol k q

/-- Cardinality $k (q - 1) + 1$ of `ColorPruferSymbol k q`. -/
theorem card_colorPruferSymbol (k q : ℕ) :
    Fintype.card (ColorPruferSymbol k q) = k * (q - 1) + 1 := by simp [ColorPruferSymbol]

/-- Cardinality $(k (q - 1) + 1)^{k - 1}$ of `ColorPruferSeq k q`. -/
theorem card_colorPruferSeq (k q : ℕ) :
    Fintype.card (ColorPruferSeq k q) = (k * (q - 1) + 1) ^ (k - 1) := by simp [ColorPruferSeq]

/-- Canonical equivalence between generalized Prüfer sequences on `Fin k` with edge labels in `X`
and `Unit` root labels and unconstrained sequences of length `k - 1` over `(Fin k × X) ⊕ Unit`. -/
def genPruferSeqUnitEquiv (k : ℕ) [NeZero k] (X : Type*) :
    SimpleGraph.GenPruferSeq (Fin k) X Unit ≃ (Fin (k - 1) → (Fin k × X) ⊕ Unit) :=
  (SimpleGraph.genPruferSeqEquivProd (Fin k) X Unit).trans <| (Equiv.prodUnique _ Unit).trans <|
    Equiv.arrowCongr (finCongr (by rw [Fintype.card_fin])) (Equiv.refl _)

/-- Explicit bijection between `ColorPruferSeq k q` and edge-decorated rooted forests on `Fin k`. -/
noncomputable def colorPruferEquivDecoratedForest {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    ColorPruferSeq k q ≃ SimpleGraph.DecoratedRootedForest (Fin k) (Fin (q - 1)) Unit := by
  have _ : NeZero k := ⟨by omega⟩
  exact (genPruferSeqUnitEquiv k (Fin (q - 1))).symm.trans
    SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm

/-- Applying `colorPruferEquivDecoratedForest` decodes the extended generalized Prüfer sequence. -/
@[simp, grind =]
theorem colorPruferEquivDecoratedForest_apply {k : ℕ} [NeZero k] (hk : 1 ≤ k) (q : ℕ)
    (w : ColorPruferSeq k q) : colorPruferEquivDecoratedForest hk q w =
      SimpleGraph.pruferDecode ((genPruferSeqUnitEquiv k (Fin (q - 1))).symm w) := rfl

/-- Applying `(colorPruferEquivDecoratedForest hk q).symm` encodes and drops the final marker. -/
@[simp, grind =]
theorem colorPruferEquivDecoratedForest_symm_apply {k : ℕ} [NeZero k] (hk : 1 ≤ k) (q : ℕ)
    (D : SimpleGraph.DecoratedRootedForest (Fin k) (Fin (q - 1)) Unit) :
    (colorPruferEquivDecoratedForest hk q).symm D =
      genPruferSeqUnitEquiv k (Fin (q - 1)) (SimpleGraph.pruferEncode D) := rfl

/-- Heterogeneous color Prüfer alphabet for chain lengths `r : Fin k → ℕ`. -/
abbrev HeteroColorSymbol {k : ℕ} (r : Fin k → ℕ) : Type := (Σ i : Fin k, Fin (r i - 1)) ⊕ Unit

/-- Heterogeneous color Prüfer sequence of length `k - 1` for chain lengths `r : Fin k → ℕ`. -/
abbrev HeteroColorPruferSeq {k : ℕ} (r : Fin k → ℕ) : Type := Fin (k - 1) → HeteroColorSymbol r

/-- Cardinality $(\sum_i r_i) - k + 1$ of `HeteroColorSymbol r` when $1 \le r_i$ for all $i$. -/
theorem card_heteroColorSymbol {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Fintype.card (HeteroColorSymbol r) = (∑ i : Fin k, r i) - k + 1 := by
  simp only [HeteroColorSymbol, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_unit]
  have hsum : (∑ i : Fin k, (r i - 1)) + k = ∑ i : Fin k, r i := by
    rw [← Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (hr i)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  omega

/-- Cardinality $((\sum_i r_i) - k + 1)^{k - 1}$ of `HeteroColorPruferSeq r` when $1 \le r_i$. -/
theorem card_heteroColorPruferSeq {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Fintype.card (HeteroColorPruferSeq r) = ((∑ i : Fin k, r i) - k + 1) ^ (k - 1) := by
  rw [Fintype.card_fun, card_heteroColorSymbol hr, Fintype.card_fin]

/-- A rooted forest on `Fin k` with heterogeneous parent-dependent edge labels: each non-root
vertex `v ∉ roots` carries an edge label in `Fin (r (forestParent v) - 1)`. -/
@[ext]
structure HeteroDecoratedRootedForest {k : ℕ} (r : Fin k → ℕ) where
  /-- Underlying simple graph of the rooted forest. -/
  graph : SimpleGraph (Fin k)
  /-- Set of root vertices, one per connected component. -/
  roots : Set (Fin k)
  /-- Proof that `graph` is a rooted forest with root set `roots`. -/
  isRootedForest : graph.IsRootedForest roots
  /-- Label in `Fin (r (forestParent v) - 1)` on the unique edge from `v ∉ roots` to its parent. -/
  parentEdgeLabel : ∀ v : {v : Fin k // v ∉ roots}, Fin (r (isRootedForest.forestParent v.1) - 1)

/-- Canonical equivalence between `HeteroDecoratedRootedForest r` and edge-decorated rooted forests
over `Σ i : Fin k, Fin (r i - 1)` whose edge labels match `forestParent`. -/
noncomputable def heteroForestEquivConsistentDecorated {k : ℕ} (r : Fin k → ℕ) :
    HeteroDecoratedRootedForest r ≃
      {D : SimpleGraph.DecoratedRootedForest (Fin k) (Σ i : Fin k, Fin (r i - 1)) Unit //
        ∀ v : {v : Fin k // v ∉ D.roots},
          (D.edgeLabel (D.isRootedForest.edgeEquivNonRoot.symm v)).1 =
            D.isRootedForest.forestParent v.1} where
  toFun H :=
    ⟨{ graph := H.graph, roots := H.roots, isRootedForest := H.isRootedForest
       edgeLabel := fun e ↦
         let v := H.isRootedForest.edgeEquivNonRoot e
         ⟨H.isRootedForest.forestParent v.1, H.parentEdgeLabel v⟩
       rootLabel := fun _ ↦ () }, fun _ ↦ by simp only [Equiv.apply_symm_apply]⟩
  invFun D :=
    { graph := D.1.graph, roots := D.1.roots, isRootedForest := D.1.isRootedForest
      parentEdgeLabel := fun v ↦
        Fin.cast (by rw [D.2 v]) (D.1.edgeLabel (D.1.isRootedForest.edgeEquivNonRoot.symm v)).2 }
  left_inv := fun ⟨_, _, _, _⟩ ↦ by
    dsimp only; congr 1; funext v; apply Fin.ext; rw [Fin.val_cast, Equiv.apply_symm_apply]
  right_inv D := Subtype.ext <| SimpleGraph.DecoratedRootedForest.ext rfl rfl
    (heq_of_eq <| funext fun e ↦ by
      dsimp only; set v := D.1.isRootedForest.edgeEquivNonRoot e
      have he : D.1.isRootedForest.edgeEquivNonRoot.symm v = e := Equiv.symm_apply_apply _ e
      refine Sigma.ext (by rw [← he]; exact (D.2 v).symm) ((Fin.heq_ext_iff ?_).mpr ?_)
      · dsimp only; rw [← he, D.2 v]
      · rw [Fin.val_cast, he])
    (heq_of_eq <| funext fun _ ↦ rfl)

/-- Finite type instance for `HeteroDecoratedRootedForest r`. -/
noncomputable instance instFintypeHeteroDecoratedRootedForest {k : ℕ} (r : Fin k → ℕ) :
    Fintype (HeteroDecoratedRootedForest r) := by
  classical exact Fintype.ofEquiv _ (heteroForestEquivConsistentDecorated r).symm

private lemma genPruferSeqUnitEquiv_symm_apply_lt (k : ℕ) [NeZero k] {X : Type*}
    (w : Fin (k - 1) → (Fin k × X) ⊕ Unit) (i : Fin (Fintype.card (Fin k)))
    (hi : i.1 < Fintype.card (Fin k) - 1) :
    ((genPruferSeqUnitEquiv k X).symm w).1 i = w ⟨i.1, by simpa [Fintype.card_fin] using hi⟩ := by
  change (if hi' : i.1 < Fintype.card (Fin k) - 1 then
    w ⟨i.1, by simpa [Fintype.card_fin] using hi'⟩ else Sum.inr ()) = _; simp only [hi, ↓reduceDIte]

private lemma genPruferSeqUnitEquiv_symm_apply_ge (k : ℕ) [NeZero k] {X : Type*}
    (w : Fin (k - 1) → (Fin k × X) ⊕ Unit) (i : Fin (Fintype.card (Fin k)))
    (hi : ¬ i.1 < Fintype.card (Fin k) - 1) :
    ((genPruferSeqUnitEquiv k X).symm w).1 i = Sum.inr () := by
  change (if hi' : i.1 < Fintype.card (Fin k) - 1 then
    w ⟨i.1, by simpa [Fintype.card_fin] using hi'⟩ else Sum.inr ()) = _; simp only [hi, ↓reduceDIte]

private lemma pruferEncode_val_apply {V X Y : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (D : SimpleGraph.DecoratedRootedForest V X Y) (i : Fin (Fintype.card V)) :
    (SimpleGraph.pruferEncode D).1 i = SimpleGraph.pruferEncodeStep D
      (SimpleGraph.encodeLeaf _ (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i)
      (SimpleGraph.encodeParentOpt _ (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i)
      ((SimpleGraph.encode_isRootedPeeling _
        (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest)).2.2.2.1 i).2.2.1 := rfl

private lemma walk_map_concat_snd {V : Type*} {G : SimpleGraph V} {T : SimpleGraph (Option V)}
    (hom : G →g T) (h_hom : ∀ x, hom x = some x) {a b : V} (p : G.Walk a b) (hne : a ≠ b)
    (hadj : T.Adj (hom b) none) : ((p.map hom).concat hadj).snd = some p.snd := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [h_hom]

private lemma encodeParentOpt_some_forestParent {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : SimpleGraph.DecoratedRootedForest V X Y) (i : Fin (Fintype.card V)) {j : V}
    (hp : SimpleGraph.encodeParentOpt (SimpleGraph.optionTreeOfForest D.graph D.roots)
      (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i = some j) :
    let ℓ := SimpleGraph.encodeLeaf (SimpleGraph.optionTreeOfForest D.graph D.roots)
      (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i
    ℓ ∉ D.roots ∧ D.isRootedForest.forestParent ℓ = j := by
  classical
  let T := SimpleGraph.optionTreeOfForest D.graph D.roots
  let hT := SimpleGraph.isTree_optionTreeOfForest D.isRootedForest
  have hP := SimpleGraph.encode_isRootedPeeling T hT; set ℓ := SimpleGraph.encodeLeaf T hT i
  obtain ⟨_, hpS, hℓp, huniq⟩ := hP.2.2.2.1 i
  have hp' : SimpleGraph.encodeParentOpt T hT i = some j := hp; rw [hp'] at hpS hℓp
  have hnot : ℓ ∉ D.roots := fun hr ↦ Option.some_ne_none j <|
    ((huniq none (SimpleGraph.none_mem_sOpt _)
      ((SimpleGraph.optionTreeOfForest_adj_some_none _ _ _).mpr hr)).trans hp').symm
  refine ⟨hnot, ?_⟩
  let Srem : Set (Option V) := SimpleGraph.sOpt (SimpleGraph.encodeRemSet T (i.1 + 1))
  obtain ⟨q_ind, hq_ind⟩ := ((SimpleGraph.encodeRemSet_spec hT (i.1 + 1) i.2).1.connected
    ⟨some j, hpS⟩ ⟨none, SimpleGraph.none_mem_sOpt _⟩).exists_isPath
  let indEmb : T.induce Srem ↪g T := SimpleGraph.Embedding.induce Srem
  let q : T.Walk (some j) none := q_ind.map indEmb.toHom
  have hℓ_not_q : some ℓ ∉ q.support := fun hm ↦ by
    have hm' : some ℓ ∈ (q_ind.map indEmb.toHom).support := hm
    rw [SimpleGraph.Walk.support_map] at hm'; obtain ⟨z, _, hz⟩ := List.mem_map.mp hm'
    have hzmem : some ℓ ∈ SimpleGraph.sOpt (SimpleGraph.encodeRemSet T (i.1 + 1)) := hz ▸ z.2
    rw [hP.2.2.1 i, SimpleGraph.sOpt_erase] at hzmem; exact (Finset.mem_erase.mp hzmem).1 rfl
  let p₁ : T.Walk (some ℓ) none := SimpleGraph.Walk.cons hℓp q
  have hp₁_path : p₁.IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hℓp q).mpr ⟨hq_ind.map indEmb.injective, hℓ_not_q⟩
  let r₀ := D.isRootedForest.rootOf ℓ
  let pF := (D.isRootedForest.reachable_rootOf ℓ).exists_path_of_dist.choose
  have hpF_path := (D.isRootedForest.reachable_rootOf ℓ).exists_path_of_dist.choose_spec.1
  let hom : D.graph →g T := ⟨Option.some, fun h ↦ h⟩
  have hnone_not_pT : none ∉ (pF.map hom).support := fun hm ↦ by
    rw [SimpleGraph.Walk.support_map] at hm
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hm; exact Option.some_ne_none z hz
  have hadj_rn : T.Adj (some r₀) none :=
    (SimpleGraph.optionTreeOfForest_adj_some_none _ _ _).mpr (D.isRootedForest.rootOf_mem_roots ℓ)
  let p₂ : T.Walk (some ℓ) none := (pF.map hom).concat hadj_rn
  have hp₂_path : p₂.IsPath := (hpF_path.map (Option.some_injective V)).concat hnone_not_pT hadj_rn
  have hp_eq : p₁ = p₂ := Subtype.ext_iff.mp
    (hT.isAcyclic.subsingleton_path (some ℓ) none |>.elim ⟨p₁, hp₁_path⟩ ⟨p₂, hp₂_path⟩)
  have hne_root : ℓ ≠ r₀ := fun h ↦ hnot (h ▸ D.isRootedForest.rootOf_mem_roots ℓ)
  have hsnd : p₂.snd = some (D.isRootedForest.forestParent ℓ) :=
    walk_map_concat_snd hom (fun _ ↦ rfl) pF hne_root hadj_rn
  exact Option.some_injective V (hsnd.symm.trans (hp_eq ▸ SimpleGraph.Walk.snd_cons q hℓp))

private lemma encodeLeaf_bijective {V : Type*} [Fintype V] [LinearOrder V]
    {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    Function.Bijective (SimpleGraph.encodeLeaf T hT) := by
  have hP := SimpleGraph.encode_isRootedPeeling T hT
  have hsub : ∀ {a b : ℕ}, a ≤ b → b ≤ Fintype.card V →
      SimpleGraph.encodeRemSet T b ⊆ SimpleGraph.encodeRemSet T a := by
    intro a b hab hb; induction b with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact Finset.Subset.rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Finset.Subset.rfl
      · exact ((hP.2.2.1 ⟨b, hb⟩).symm ▸ Finset.erase_subset _ _).trans
          (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb))
  have hlt_ne : ∀ i j : Fin (Fintype.card V), i.1 < j.1 →
      SimpleGraph.encodeLeaf T hT i ≠ SimpleGraph.encodeLeaf T hT j := fun i j hij heq ↦ by
    have hmem := hsub hij j.2.le (hP.2.2.2.1 j).1
    rw [hP.2.2.1 i, ← heq] at hmem; exact Finset.notMem_erase _ _ hmem
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, Fintype.card_fin _⟩
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hlt
  · exact absurd hij (hlt_ne i j hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (hlt_ne j i hlt)

private lemma encodeLeaf_mem_roots_iff {V X : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (D : SimpleGraph.DecoratedRootedForest V X Unit) (i : Fin (Fintype.card V)) :
    SimpleGraph.encodeLeaf (SimpleGraph.optionTreeOfForest D.graph D.roots)
      (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i ∈ D.roots ↔
      (SimpleGraph.pruferEncode D).1 i = Sum.inr () := by
  let T := SimpleGraph.optionTreeOfForest D.graph D.roots
  let hT := SimpleGraph.isTree_optionTreeOfForest D.isRootedForest
  have hP := SimpleGraph.encode_isRootedPeeling T hT
  rcases hp : SimpleGraph.encodeParentOpt T hT i with _ | j
  · have hr : SimpleGraph.encodeLeaf T hT i ∈ D.roots :=
      (SimpleGraph.optionTreeOfForest_adj_some_none _ _ _).mp
        (by have h := (hP.2.2.2.1 i).2.2.1; rwa [hp] at h)
    rw [pruferEncode_val_apply]
    have hstep : ∀ (p : Option V) (ha : T.Adj (some (SimpleGraph.encodeLeaf T hT i)) p),
        p = none → SimpleGraph.pruferEncodeStep D (SimpleGraph.encodeLeaf T hT i) p ha =
          Sum.inr () := by rintro _ _ rfl; rfl
    exact ⟨fun _ ↦ hstep _ _ hp, fun _ ↦ hr⟩
  · obtain ⟨hnot, _⟩ := encodeParentOpt_some_forestParent D i hp; rw [pruferEncode_val_apply]
    have hstep : ∀ (p : Option V) (ha : T.Adj (some (SimpleGraph.encodeLeaf T hT i)) p),
        p = some j → SimpleGraph.pruferEncodeStep D (SimpleGraph.encodeLeaf T hT i) p ha ≠
          Sum.inr () := by rintro _ _ rfl h; cases h
    exact ⟨fun hr ↦ absurd hr hnot, fun hs ↦ absurd hs (hstep _ _ hp)⟩

private lemma pruferEncode_eq_inl_iff {V X : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (D : SimpleGraph.DecoratedRootedForest V X Unit) (i : Fin (Fintype.card V)) (p : V) (c : X) :
    (SimpleGraph.pruferEncode D).1 i = Sum.inl (p, c) ↔
      ∃ hnot : SimpleGraph.encodeLeaf (SimpleGraph.optionTreeOfForest D.graph D.roots)
          (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i ∉ D.roots,
        D.isRootedForest.forestParent
            (SimpleGraph.encodeLeaf (SimpleGraph.optionTreeOfForest D.graph D.roots)
              (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i) = p ∧
          D.edgeLabel (D.isRootedForest.edgeEquivNonRoot.symm
            ⟨SimpleGraph.encodeLeaf (SimpleGraph.optionTreeOfForest D.graph D.roots)
              (SimpleGraph.isTree_optionTreeOfForest D.isRootedForest) i, hnot⟩) = c := by
  let T := SimpleGraph.optionTreeOfForest D.graph D.roots
  let hT := SimpleGraph.isTree_optionTreeOfForest D.isRootedForest
  have hP := SimpleGraph.encode_isRootedPeeling T hT
  rcases hp : SimpleGraph.encodeParentOpt T hT i with _ | j
  · have hr : SimpleGraph.encodeLeaf T hT i ∈ D.roots :=
      (SimpleGraph.optionTreeOfForest_adj_some_none _ _ _).mp
        (by have h := (hP.2.2.2.1 i).2.2.1; rwa [hp] at h)
    rw [pruferEncode_val_apply]
    have hstep : ∀ (q : Option V) (ha : T.Adj (some (SimpleGraph.encodeLeaf T hT i)) q),
        q = none → SimpleGraph.pruferEncodeStep D (SimpleGraph.encodeLeaf T hT i) q ha ≠
          Sum.inl (p, c) := by rintro _ _ rfl h; cases h
    exact ⟨fun hs ↦ absurd hs (hstep _ _ hp), fun ⟨hnot, _⟩ ↦ absurd hr hnot⟩
  · obtain ⟨hnot, hfp⟩ := encodeParentOpt_some_forestParent D i hp; rw [pruferEncode_val_apply]
    have hlem : ∀ (q : Option V) (ha : T.Adj (some (SimpleGraph.encodeLeaf T hT i)) q)
        (hq : q = some j), SimpleGraph.pruferEncodeStep D (SimpleGraph.encodeLeaf T hT i) q ha =
          Sum.inl (j, D.edgeLabel ⟨s(SimpleGraph.encodeLeaf T hT i, j),
            (SimpleGraph.optionTreeOfForest_adj_some _ _ _ _).mp (hq ▸ ha)⟩) := by
      rintro _ _ rfl; rfl
    have hedge : D.isRootedForest.edgeEquivNonRoot.symm ⟨SimpleGraph.encodeLeaf T hT i, hnot⟩ =
        ⟨s(SimpleGraph.encodeLeaf T hT i, j), (SimpleGraph.optionTreeOfForest_adj_some _ _ _ _).mp
          (by have h := (hP.2.2.2.1 i).2.2.1; rwa [hp] at h)⟩ := Subtype.ext <| by
      change s(SimpleGraph.encodeLeaf T hT i,
        D.isRootedForest.forestParent (SimpleGraph.encodeLeaf T hT i)) = _; rw [hfp]
    rw [hlem _ _ hp, ← hedge]
    constructor
    · intro hs; injection hs with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
      exact ⟨hnot, hfp, rfl⟩
    · rintro ⟨_, rfl, rfl⟩; rw [hfp]

private def finCardInitEquiv (k : ℕ) :
    {i : Fin (Fintype.card (Fin k)) // i.1 < Fintype.card (Fin k) - 1} ≃ Fin (k - 1) where
  toFun i := ⟨i.1.1, i.2.trans_eq (congrArg (· - 1) (Fintype.card_fin k))⟩
  invFun idx :=
    have hk_eq : k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    ⟨⟨idx.1, (Nat.lt_of_lt_of_le idx.2 (Nat.sub_le k 1)).trans_eq hk_eq⟩,
      idx.2.trans_eq (congrArg (· - 1) hk_eq)⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

private lemma card_erase_last_filter_symm (k : ℕ) [NeZero k] {X : Type*}
    (w : Fin (k - 1) → (Fin k × X) ⊕ Unit) (P : (Fin k × X) ⊕ Unit → Prop) [DecidablePred P] :
    (((Finset.univ : Finset (Fin (Fintype.card (Fin k)))).filter
        (fun i ↦ P (((genPruferSeqUnitEquiv k X).symm w).1 i))).erase
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).card =
      (Finset.univ.filter (fun idx : Fin (k - 1) ↦ P (w idx))).card := by
  let last : Fin (Fintype.card (Fin k)) :=
    ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlt : ∀ i : Fin (Fintype.card (Fin k)), i ≠ last → i.1 < Fintype.card (Fin k) - 1 :=
    fun i hne ↦ by
      have hi2 := i.2; have hnev : i.1 ≠ Fintype.card (Fin k) - 1 := fun hv ↦ hne (Fin.ext hv)
      omega
  refine Finset.card_bij
    (fun i hi ↦ finCardInitEquiv k ⟨i, hlt i (Finset.mem_erase.mp hi).1⟩) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((finCardInitEquiv k).injective h)) ?_
  · intro i hi; obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi; rw [Finset.mem_filter] at hmem ⊢
    rw [genPruferSeqUnitEquiv_symm_apply_lt k w i (hlt i hne)] at hmem
    exact ⟨Finset.mem_univ _, hmem.2⟩
  · intro idx hidx; rw [Finset.mem_filter] at hidx
    let sub := (finCardInitEquiv k).symm idx
    refine ⟨sub.1, Finset.mem_erase.mpr ⟨fun he ↦ ?_, ?_⟩,
      (finCardInitEquiv k).apply_symm_apply idx⟩
    · have h2 := sub.2; rw [he] at h2; exact lt_irrefl _ h2
    · rw [Finset.mem_filter, genPruferSeqUnitEquiv_symm_apply_lt k w sub.1 sub.2]
      have heq : (⟨sub.1.1, by simpa [Fintype.card_fin] using sub.2⟩ : Fin (k - 1)) = idx :=
        (finCardInitEquiv k).apply_symm_apply idx
      rw [heq]; exact ⟨Finset.mem_univ _, hidx.2⟩

/-- Root-multiplicity correspondence under `colorPruferEquivDecoratedForest`: the number of roots
of the decoded forest equals one plus the multiplicity of `Sum.inr ()` in `w`. -/
theorem card_roots_colorPruferEquivDecoratedForest {k : ℕ} (hk : 1 ≤ k) (q : ℕ)
    (w : ColorPruferSeq k q)
    [DecidablePred (· ∈ (colorPruferEquivDecoratedForest hk q w).roots)] :
    (Finset.univ.filter (fun v : Fin k ↦ v ∈ (colorPruferEquivDecoratedForest hk q w).roots)).card =
      (Finset.univ.filter (fun idx : Fin (k - 1) ↦ w idx = Sum.inr ())).card + 1 := by
  have _ : NeZero k := ⟨by omega⟩
  let D := colorPruferEquivDecoratedForest hk q w
  let s := (genPruferSeqUnitEquiv k (Fin (q - 1))).symm w
  have hs_enc : SimpleGraph.pruferEncode D = s := SimpleGraph.pruferEncode_pruferDecode s
  let hT := SimpleGraph.isTree_optionTreeOfForest D.isRootedForest
  let eLeaf : Fin (Fintype.card (Fin k)) ≃ Fin k := Equiv.ofBijective _ (encodeLeaf_bijective hT)
  have h1 : (Finset.univ.filter (fun v : Fin k ↦ v ∈ D.roots)).card =
      (Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ s.1 i = Sum.inr ())).card := by
    refine Finset.card_bij (fun v _ ↦ eLeaf.symm v) ?_ (fun _ _ _ _ h ↦ eLeaf.symm.injective h) ?_
    · intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hs_enc, ← encodeLeaf_mem_roots_iff]
      change eLeaf (eLeaf.symm v) ∈ D.roots; rw [Equiv.apply_symm_apply]; exact hv.2
    · intro i hi; rw [Finset.mem_filter] at hi
      refine ⟨eLeaf i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eLeaf.symm_apply_apply i⟩
      change SimpleGraph.encodeLeaf _ hT i ∈ D.roots
      rw [encodeLeaf_mem_roots_iff, hs_enc]; exact hi.2
  change (Finset.univ.filter (fun v : Fin k ↦ v ∈ D.roots)).card = _; rw [h1]
  have hlast : (⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin k))) ∈ Finset.univ.filter (fun i ↦ s.1 i = Sum.inr ()) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      genPruferSeqUnitEquiv_symm_apply_ge k w _ (lt_irrefl _)⟩
  rw [← Finset.card_erase_add_one hlast, card_erase_last_filter_symm k w (· = Sum.inr ())]

/-- Edge-symbol multiplicity correspondence under `colorPruferEquivDecoratedForest`: for each
directed colored edge symbol `(p, c)`, the number of non-root vertices with parent `p` and edge
color `c` equals the multiplicity of `Sum.inl (p, c)` in `w`. -/
theorem card_parentEdge_colorPruferEquivDecoratedForest {k : ℕ} (hk : 1 ≤ k) (q : ℕ)
    (w : ColorPruferSeq k q) (p : Fin k) (c : Fin (q - 1))
    [DecidablePred (· ∈ (colorPruferEquivDecoratedForest hk q w).roots)] :
    let D := colorPruferEquivDecoratedForest hk q w
    (Finset.univ.filter (fun v : {v : Fin k // v ∉ D.roots} ↦
      D.isRootedForest.forestParent v.1 = p ∧
        D.edgeLabel (D.isRootedForest.edgeEquivNonRoot.symm v) = c)).card =
      (Finset.univ.filter (fun idx : Fin (k - 1) ↦ w idx = Sum.inl (p, c))).card := by
  have _ : NeZero k := ⟨by omega⟩
  intro D; let s := (genPruferSeqUnitEquiv k (Fin (q - 1))).symm w
  have hs_enc : SimpleGraph.pruferEncode D = s := SimpleGraph.pruferEncode_pruferDecode s
  let T := SimpleGraph.optionTreeOfForest D.graph D.roots
  let hT := SimpleGraph.isTree_optionTreeOfForest D.isRootedForest
  let eLeaf : Fin (Fintype.card (Fin k)) ≃ Fin k := Equiv.ofBijective _ (encodeLeaf_bijective hT)
  have h1 : (Finset.univ.filter (fun v : {v : Fin k // v ∉ D.roots} ↦
      D.isRootedForest.forestParent v.1 = p ∧
        D.edgeLabel (D.isRootedForest.edgeEquivNonRoot.symm v) = c)).card =
      (Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ s.1 i = Sum.inl (p, c))).card := by
    refine Finset.card_bij (fun v _ ↦ eLeaf.symm v.1) ?_
      (fun _ _ _ _ h ↦ Subtype.ext (eLeaf.symm.injective h)) ?_
    · intro v hv; rw [Finset.mem_filter] at hv ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hs_enc, pruferEncode_eq_inl_iff]
      have hev : SimpleGraph.encodeLeaf T hT (eLeaf.symm v.1) = v.1 := eLeaf.apply_symm_apply v.1
      have hv2 : SimpleGraph.encodeLeaf T hT (eLeaf.symm v.1) ∉ D.roots := by rw [hev]; exact v.2
      refine ⟨hv2, by rw [hev]; exact hv.2.1, ?_⟩
      rw [show (⟨SimpleGraph.encodeLeaf T hT (eLeaf.symm v.1), hv2⟩ : {u // u ∉ D.roots}) = v
        from Subtype.ext hev]; exact hv.2.2
    · intro i hi; rw [Finset.mem_filter] at hi
      have hi' := hi.2; rw [← hs_enc, pruferEncode_eq_inl_iff] at hi'
      obtain ⟨hnot, hfp, hcol⟩ := hi'
      exact ⟨⟨eLeaf i, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp, hcol⟩,
        eLeaf.symm_apply_apply i⟩
  have hnot_last : (⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin k))) ∉ Finset.univ.filter (fun i ↦ s.1 i = Sum.inl (p, c)) := by
    rw [Finset.mem_filter]; rintro ⟨_, h⟩
    rw [genPruferSeqUnitEquiv_symm_apply_ge k w _ (lt_irrefl _)] at h; cases h
  rw [h1, ← Finset.erase_eq_of_notMem hnot_last,
    card_erase_last_filter_symm k w (· = Sum.inl (p, c))]

/-- Equivalence between heterogeneous color Prüfer sequences and consistent generalized Prüfer
sequences on `Fin k`. -/
noncomputable def heteroColorSeqEquivConsistentGen (k : ℕ) [NeZero k] (r : Fin k → ℕ) :
    HeteroColorPruferSeq r ≃
      {s : SimpleGraph.GenPruferSeq (Fin k) (Σ i : Fin k, Fin (r i - 1)) Unit //
        ∀ i : Fin (Fintype.card (Fin k)),
          ∀ j : Fin k, ∀ ic : (Σ i : Fin k, Fin (r i - 1)), s.1 i = Sum.inl (j, ic) → ic.1 = j} :=
  let X := Σ i : Fin k, Fin (r i - 1)
  let liftSym : HeteroColorSymbol r → (Fin k × X) ⊕ Unit
    | Sum.inl ⟨j, c⟩ => Sum.inl (j, ⟨j, c⟩)
    | Sum.inr u => Sum.inr u
  let dropSym : (Fin k × X) ⊕ Unit → HeteroColorSymbol r
    | Sum.inl (_, ic) => Sum.inl ic
    | Sum.inr u => Sum.inr u
  { toFun := fun w ↦
      ⟨(genPruferSeqUnitEquiv k X).symm (fun idx ↦ liftSym (w idx)), fun i j ic hs ↦ by
        by_cases hi : i.1 < Fintype.card (Fin k) - 1
        · rw [genPruferSeqUnitEquiv_symm_apply_lt k _ i hi] at hs
          cases hw : w ⟨i.1, by simpa [Fintype.card_fin] using hi⟩ with
          | inl jc =>
            rcases jc with ⟨j', c'⟩; rw [hw] at hs; injection hs with hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
          | inr _ => rw [hw] at hs; cases hs
        · rw [genPruferSeqUnitEquiv_symm_apply_ge k _ i hi] at hs; cases hs⟩
    invFun := fun s idx ↦ dropSym (genPruferSeqUnitEquiv k X s.1 idx)
    left_inv := fun w ↦ funext fun idx ↦ by
      dsimp only; rw [Equiv.apply_symm_apply]; rcases w idx with ⟨j, c⟩ | u <;> rfl
    right_inv := fun s ↦ Subtype.ext <| (genPruferSeqUnitEquiv k X).injective <|
      funext fun idx ↦ by
        dsimp only; rw [Equiv.apply_symm_apply]
        have hcard : idx.1 < Fintype.card (Fin k) - 1 :=
          idx.2.trans_eq (congrArg (· - 1) (Fintype.card_fin k).symm)
        have hdef : genPruferSeqUnitEquiv k X s.1 idx =
            s.1.1 ⟨idx.1, lt_of_lt_of_le hcard (Nat.sub_le _ 1)⟩ := rfl
        cases hs : genPruferSeqUnitEquiv k X s.1 idx with
        | inl p =>
          rcases p with ⟨j, ⟨j', c⟩⟩
          have hij : j' = j :=
            s.2 ⟨idx.1, lt_of_lt_of_le hcard (Nat.sub_le _ 1)⟩ j ⟨j', c⟩ (hdef.symm.trans hs)
          subst hij; rfl
        | inr _ => rfl }

private lemma consistentGen_iff_consistentDecorated (k : ℕ) [NeZero k] (r : Fin k → ℕ) :
    ∀ s : SimpleGraph.GenPruferSeq (Fin k) (Σ i : Fin k, Fin (r i - 1)) Unit,
      (∀ i : Fin (Fintype.card (Fin k)),
        ∀ j : Fin k, ∀ ic : (Σ i : Fin k, Fin (r i - 1)), s.1 i = Sum.inl (j, ic) → ic.1 = j) ↔
      (∀ v : {v : Fin k // v ∉ (SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm s).roots},
        ((SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm s).edgeLabel
          ((SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm
            s).isRootedForest.edgeEquivNonRoot.symm v)).1 =
          (SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm s).isRootedForest.forestParent
            v.1) := by
  intro s; set D := SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm s
  have hs_enc : SimpleGraph.pruferEncode D = s := SimpleGraph.pruferEncode_pruferDecode s
  let T := SimpleGraph.optionTreeOfForest D.graph D.roots
  let hT := SimpleGraph.isTree_optionTreeOfForest D.isRootedForest
  let eLeaf : Fin (Fintype.card (Fin k)) ≃ Fin k := Equiv.ofBijective _ (encodeLeaf_bijective hT)
  refine ⟨fun hs v ↦ ?_, fun hD i j ic hs_i ↦ ?_⟩
  · let i := eLeaf.symm v.1
    have hev : SimpleGraph.encodeLeaf T hT i = v.1 := eLeaf.apply_symm_apply v.1
    have hv2 : SimpleGraph.encodeLeaf T hT i ∉ D.roots := by rw [hev]; exact v.2
    have hsub : (⟨SimpleGraph.encodeLeaf T hT i, hv2⟩ : {u : Fin k // u ∉ D.roots}) = v :=
      Subtype.ext hev
    exact hs i _ _ (by
      rw [← hs_enc, pruferEncode_eq_inl_iff]; exact ⟨hv2, by rw [hev], by rw [hsub]⟩)
  · rw [← hs_enc, pruferEncode_eq_inl_iff] at hs_i; obtain ⟨hnot, hfp, hlab⟩ := hs_i
    exact (congrArg Sigma.fst hlab).symm.trans ((hD ⟨_, hnot⟩).trans hfp)

/-- Explicit bijection between `HeteroColorPruferSeq r` and `HeteroDecoratedRootedForest r`. -/
noncomputable def heteroColorPruferEquivForest {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ) :
    HeteroColorPruferSeq r ≃ HeteroDecoratedRootedForest r :=
  have _ : NeZero k := ⟨by omega⟩
  (heteroColorSeqEquivConsistentGen k r).trans <|
    (Equiv.subtypeEquiv SimpleGraph.decoratedRootedForestEquivGenPruferSeq.symm
      (by exact consistentGen_iff_consistentDecorated k r)).trans
      (heteroForestEquivConsistentDecorated r).symm

/-- Cardinality $((\sum_i r_i) - k + 1)^{k - 1}$ of `HeteroDecoratedRootedForest r`. -/
theorem card_heteroDecoratedRootedForest {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Fintype.card (HeteroDecoratedRootedForest r) = ((∑ i : Fin k, r i) - k + 1) ^ (k - 1) := by
  rw [← Fintype.card_congr (heteroColorPruferEquivForest hk r), card_heteroColorPruferSeq hr]

/-- Maximal tree-type diagram count $t_k^{(q)} = 2^{k - 1} q^k (k (q - 1) + 1)^{k - 2}$. -/
noncomputable def maxTreeDiagramCount (k q : ℕ) : ℝ :=
  (2 : ℝ) ^ ((k : ℤ) - 1) * (q : ℝ) ^ k * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ ((k : ℤ) - 2)

/-- Definitional unfolding of `maxTreeDiagramCount`. -/
theorem maxTreeDiagramCount_def (k q : ℕ) : maxTreeDiagramCount k q =
    (2 : ℝ) ^ ((k : ℤ) - 1) * (q : ℝ) ^ k * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ ((k : ℤ) - 2) := rfl

/-- Heterogeneous maximal tree-type diagram count
$t_{r_1, \dots, r_k} = 2^{k - 1} ((\sum_i r_i) - k + 1)^{k - 2} \prod_{i=1}^k r_i$. -/
noncomputable def heteroMaxTreeDiagramCount {k : ℕ} (r : Fin k → ℕ) : ℝ :=
  (2 : ℝ) ^ ((k : ℤ) - 1) * (((∑ i : Fin k, r i) - k + 1 : ℕ) : ℝ) ^ ((k : ℤ) - 2) *
    ∏ i : Fin k, (r i : ℝ)

/-- Definitional unfolding of `heteroMaxTreeDiagramCount`. -/
theorem heteroMaxTreeDiagramCount_def {k : ℕ} (r : Fin k → ℕ) : heteroMaxTreeDiagramCount r =
    (2 : ℝ) ^ ((k : ℤ) - 1) * (((∑ i : Fin k, r i) - k + 1 : ℕ) : ℝ) ^ ((k : ℤ) - 2) *
      ∏ i : Fin k, (r i : ℝ) := rfl

/-- Specialization of `heteroMaxTreeDiagramCount` to constant chain length $r_i = q$. -/
theorem heteroMaxTreeDiagramCount_const (k q : ℕ) :
    heteroMaxTreeDiagramCount (fun _ : Fin k ↦ q) = maxTreeDiagramCount k q := by
  rw [heteroMaxTreeDiagramCount_def, maxTreeDiagramCount_def]
  simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    show k * q - k = k * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]
  ring

/-- Two-edge chain specialization $t_k^{(2)} = 2^{2 k - 1} (k + 1)^{k - 2}$ for $k \ge 1$. -/
theorem maxTreeDiagramCount_two {k : ℕ} (hk : 1 ≤ k) :
    maxTreeDiagramCount k 2 = (2 : ℝ) ^ (2 * k - 1) * (k + 1 : ℝ) ^ ((k : ℤ) - 2) := by
  rw [maxTreeDiagramCount_def, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    Nat.cast_ofNat, show (k * (2 - 1) + 1 : ℕ) = k + 1 by omega, Nat.cast_add, Nat.cast_one,
    ← pow_add, show k - 1 + k = 2 * k - 1 by omega]

/-- Triangle specialization $t_k^{(3)} = 2^{k - 1} 3^k (2 k + 1)^{k - 2}$ for $k \ge 1$. -/
theorem maxTreeDiagramCount_three {k : ℕ} (hk : 1 ≤ k) : maxTreeDiagramCount k 3 =
    (2 : ℝ) ^ (k - 1) * (3 : ℝ) ^ k * (2 * k + 1 : ℝ) ^ ((k : ℤ) - 2) := by
  have h3 : ((k * (3 - 1) + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    rw [show k * (3 - 1) + 1 = 2 * k + 1 by omega]; push_cast; ring
  rw [maxTreeDiagramCount_def, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    Nat.cast_ofNat, h3]

/-- Single-element base case $t_1^{(q)} = 1$ for $q \ge 1$. -/
theorem maxTreeDiagramCount_one_left {q : ℕ} (hq : 1 ≤ q) : maxTreeDiagramCount 1 q = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [maxTreeDiagramCount_def, show 1 * (q - 1) + 1 = q by omega, Nat.cast_one, sub_self,
    show (1 : ℤ) - 2 = -1 by ring, zpow_zero, one_mul, pow_one, zpow_neg_one, mul_inv_cancel₀ hq0]

/-- Two-element evaluation $t_2^{(q)} = 2 q^2$ for all $q \in \mathbb{N}$. -/
theorem maxTreeDiagramCount_two_left (q : ℕ) : maxTreeDiagramCount 2 q = 2 * (q : ℝ) ^ 2 := by
  rw [maxTreeDiagramCount_def]; norm_num

/-- Rooted-edge double-counting identity for `maxTreeDiagramCount k q` ($1 \le k$, $1 \le q$). -/
theorem mul_maxTreeDiagramCount_eq_card_decoratedForest {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ((k : ℝ) * ((q : ℝ) - 1) + 1) * maxTreeDiagramCount k q =
      (2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k *
        (Fintype.card (SimpleGraph.DecoratedRootedForest (Fin k) (Fin (q - 1)) Unit) : ℝ) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [SimpleGraph.card_decoratedRootedForest, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_unit, mul_one, Nat.cast_pow, maxTreeDiagramCount_def]
  set M : ℕ := k * (q - 1) + 1
  have hM_cast : (k : ℝ) * ((q : ℝ) - 1) + 1 = (M : ℝ) := by
    dsimp [M]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  rw [hM_cast, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    show ((k : ℤ) - 2) = ((k - 1 : ℕ) : ℤ) - 1 by omega, zpow_sub₀ hM_ne, zpow_natCast, zpow_one]
  field_simp [hM_ne]

/-- Heterogeneous rooted-edge double-counting identity for `heteroMaxTreeDiagramCount r`. -/
theorem mul_heteroMaxTreeDiagramCount_eq_card_forest {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    (((∑ i : Fin k, r i) - k + 1 : ℕ) : ℝ) * heteroMaxTreeDiagramCount r =
      (2 : ℝ) ^ (k - 1) * (∏ i : Fin k, (r i : ℝ)) *
        (Fintype.card (HeteroDecoratedRootedForest r) : ℝ) := by
  rw [card_heteroDecoratedRootedForest hk hr, Nat.cast_pow, heteroMaxTreeDiagramCount_def]
  set M : ℕ := (∑ i : Fin k, r i) - k + 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    show ((k : ℤ) - 2) = ((k - 1 : ℕ) : ℤ) - 1 by omega, zpow_sub₀ hM_ne, zpow_natCast, zpow_one]
  field_simp [hM_ne]

/-! ### 2. Fiber-Multiplicity Sequence Enumeration -/

/-- Predicate on a multiplicity vector $s : \mathrm{Fin}\,m \to \mathbb{N}$ asserting
$\sum_{j=1}^m s_j = u$ and $\sum_{j=1}^m j s_j = n$. -/
def IsMultCountVec (m n u : ℕ) (s : Fin m → ℕ) : Prop :=
  (∑ i : Fin m, s i = u) ∧ (∑ i : Fin m, (i.1 + 1) * s i = n)

/-- Definitional unfolding of `IsMultCountVec`. -/
theorem isMultCountVec_def (m n u : ℕ) (s : Fin m → ℕ) :
    IsMultCountVec m n u s ↔ (∑ i : Fin m, s i = u) ∧ (∑ i : Fin m, (i.1 + 1) * s i = n) := Iff.rfl

/-- Characterization of `IsMultCountVec`. -/
@[simp, grind =]
theorem isMultCountVec_iff (m n u : ℕ) (s : Fin m → ℕ) :
    IsMultCountVec m n u s ↔ (∑ i : Fin m, s i = u) ∧ (∑ i : Fin m, (i.1 + 1) * s i = n) := Iff.rfl

/-- Finite set of multiplicity count vectors satisfying `IsMultCountVec m n u s`. -/
def multCountVecs (m n u : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Nat.antidiagonalTuple m u).filter (fun s ↦ ∑ i : Fin m, (i.1 + 1) * s i = n)

/-- Membership in `multCountVecs m n u` is equivalent to `IsMultCountVec m n u s`. -/
@[simp, grind =]
theorem mem_multCountVecs {m n u : ℕ} {s : Fin m → ℕ} :
    s ∈ multCountVecs m n u ↔ IsMultCountVec m n u s := by
  simp [multCountVecs, IsMultCountVec, Finset.Nat.mem_antidiagonalTuple]

private lemma multCountVecs_zero_right {m n : ℕ} (hn : 1 ≤ n) : multCountVecs m n 0 = ∅ := by
  ext s; simp only [mem_multCountVecs, Finset.notMem_empty, iff_false]; rintro ⟨h0, htot⟩
  have hs0 : ∀ i : Fin m, s i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h0)
  simp [hs0] at htot; omega

/-- Fiber-multiplicity count vector of `w : Fin n → α`: entry `i` counts symbols of fiber size
`i.1 + 1`. -/
def seqMultVec {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (w : Fin n → α) : Fin n → ℕ :=
  fun i ↦ (Finset.univ.filter
    (fun a : α ↦ (Finset.univ.filter (fun idx : Fin n ↦ w idx = a)).card = i.1 + 1)).card

/-- Definitional unfolding of `seqMultVec`. -/
theorem seqMultVec_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (w : Fin n → α) :
    seqMultVec w = fun i ↦ (Finset.univ.filter
      (fun a : α ↦ (Finset.univ.filter (fun idx : Fin n ↦ w idx = a)).card = i.1 + 1)).card := rfl

/-- Evaluation of `seqMultVec w` at index `i`. -/
@[simp, grind =]
theorem seqMultVec_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (w : Fin n → α)
    (i : Fin n) : seqMultVec w i = (Finset.univ.filter
      (fun a : α ↦ (Finset.univ.filter (fun idx : Fin n ↦ w idx = a)).card = i.1 + 1)).card := rfl

/-- Finite set of sequences `w : Fin n → α` with fiber-multiplicity vector `s`. -/
def seqsOfMultVec (α : Type*) [Fintype α] [DecidableEq α] {n : ℕ} (s : Fin n → ℕ) :
    Finset (Fin n → α) := Finset.univ.filter (fun w ↦ seqMultVec w = s)

/-- Membership characterization for `seqsOfMultVec`. -/
@[simp, grind =]
theorem mem_seqsOfMultVec {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {s : Fin n → ℕ}
    {w : Fin n → α} : w ∈ seqsOfMultVec α s ↔ seqMultVec w = s := by simp [seqsOfMultVec]

private lemma image_eq_biUnion_multBucket {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (w : Fin n → α) :
    let bucket (i : Fin n) : Finset α := Finset.univ.filter
      (fun a : α ↦ (Finset.univ.filter (fun idx : Fin n ↦ w idx = a)).card = i.1 + 1)
    (((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint bucket) ∧
      Finset.univ.image w = Finset.univ.biUnion bucket := by
  intro bucket
  refine ⟨fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun a hai haj ↦ hij (Fin.ext ?_), ?_⟩
  · have h1 := (Finset.mem_filter.mp hai).2; have h2 := (Finset.mem_filter.mp haj).2; omega
  · ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, bucket,
      Finset.mem_filter]
    refine ⟨fun ⟨idx, h⟩ ↦ ?_, fun ⟨_, hc⟩ ↦ ?_⟩
    · subst h; set c := (Finset.univ.filter (fun j : Fin n ↦ w j = w idx)).card
      have hpos : 1 ≤ c := Finset.card_pos.mpr
        ⟨idx, (by simp : idx ∈ Finset.univ.filter (fun j : Fin n ↦ w j = w idx))⟩
      have hle : c ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact ⟨⟨c - 1, by omega⟩, (Nat.sub_add_cancel hpos).symm⟩
    · obtain ⟨idx, hidx⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter (fun idx : Fin n ↦ w idx = a)).card)
      exact ⟨idx, (Finset.mem_filter.mp hidx).2⟩

/-- Every sequence `w : Fin n → α` satisfies `IsMultCountVec n n (image w).card (seqMultVec w)`. -/
theorem isMultCountVec_seqMultVec {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (w : Fin n → α) :
    IsMultCountVec n n (Finset.univ.image w).card (seqMultVec w) := by
  obtain ⟨hdisj, himg⟩ := image_eq_biUnion_multBucket w
  refine ⟨by rw [himg, Finset.card_biUnion hdisj]; rfl, ?_⟩
  have htot : ∑ a ∈ Finset.univ.image w,
      (Finset.univ.filter (fun idx : Fin n ↦ w idx = a)).card = n := by
    simpa using (Finset.card_eq_sum_card_image w (Finset.univ : Finset (Fin n))).symm
  rw [himg, Finset.sum_biUnion hdisj] at htot
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans htot
  rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.sum_const,
    smul_eq_mul, mul_comm]; rfl

private def genSeqMultVec (m : ℕ) {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (w : ι → α) : Fin m → ℕ :=
  fun i ↦ (Finset.univ.filter
    (fun a : α ↦ (Finset.univ.filter (fun idx : ι ↦ w idx = a)).card = i.1 + 1)).card

private def genSeqsOfMultVec (m : ℕ) (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (s : Fin m → ℕ) : Finset (ι → α) :=
  Finset.univ.filter (fun w ↦ genSeqMultVec m w = s)

private lemma genSeqMultVec_extend {m : ℕ} {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (i₀ : Fin m) (a₀ : α) (B : Finset ι) (hB : B.card = i₀.1 + 1)
    (w' : {x : ι // x ∉ B} → {a : α // a ≠ a₀}) :
    let w : ι → α := fun x ↦ if hx : x ∈ B then a₀ else (w' ⟨x, hx⟩).1
    Finset.univ.filter (fun idx : ι ↦ w idx = a₀) = B ∧
      genSeqMultVec m w = Function.update (genSeqMultVec m w') i₀ (genSeqMultVec m w' i₀ + 1) := by
  intro w
  have hfib_a₀ : Finset.univ.filter (fun idx : ι ↦ w idx = a₀) = B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    split_ifs with hx
    · simp [hx]
    · exact ⟨fun h ↦ absurd h (w' ⟨x, hx⟩).2, fun h ↦ absurd h hx⟩
  have hfib_ne : ∀ (a : α) (ha : a ≠ a₀),
      (Finset.univ.filter (fun idx : ι ↦ w idx = a)).card =
        (Finset.univ.filter (fun y : {x : ι // x ∉ B} ↦ w' y = ⟨a, ha⟩)).card := fun a ha ↦ by
    refine Finset.card_bij (fun x hx ↦ ⟨x, fun hxB ↦ ha
        ((Finset.mem_filter.mp hx).2.symm.trans (by simp [w, hxB]))⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro x hx; have hwx := (Finset.mem_filter.mp hx).2
      have hxB : x ∉ B := fun hB' ↦ ha (hwx.symm.trans (by simp [w, hB']))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by simpa [w, hxB] using hwx)⟩
    · intro y hy; have hy' := congrArg Subtype.val (Finset.mem_filter.mp hy).2
      exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [w, y.2] using hy'⟩,
        Subtype.ext rfl⟩
  refine ⟨hfib_a₀, funext fun i ↦ ?_⟩; by_cases hi : i = i₀
  · subst hi; rw [Function.update_self]
    have ha₀_mem : a₀ ∈ Finset.univ.filter
        (fun a : α ↦ (Finset.univ.filter (fun idx : ι ↦ w idx = a)).card = i.1 + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfib_a₀, hB]⟩
    change (Finset.univ.filter _).card = _; rw [← Finset.card_erase_add_one ha₀_mem]
    refine congrArg (· + 1) (Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_)
    · intro a ha; obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha; rw [Finset.mem_filter] at hmem ⊢
      exact ⟨Finset.mem_univ _, (hfib_ne a hne).symm.trans hmem.2⟩
    · intro b hb; rw [Finset.mem_filter] at hb
      exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hfib_ne b.1 b.2).trans hb.2⟩⟩, Subtype.ext rfl⟩
  · rw [Function.update_of_ne hi]
    have hne_c : i.1 + 1 ≠ i₀.1 + 1 := fun h ↦ hi (Fin.ext (by omega))
    refine Finset.card_bij (fun a ha ↦ ⟨a, fun heq ↦ ?_⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · rw [Finset.mem_filter] at ha; rw [heq, hfib_a₀, hB] at ha; exact hne_c ha.2.symm
    · intro a ha; rw [Finset.mem_filter] at ha ⊢
      have hne_a : a ≠ a₀ := fun heq ↦ by rw [heq, hfib_a₀, hB] at ha; exact hne_c ha.2.symm
      exact ⟨Finset.mem_univ _, (hfib_ne a hne_a).symm.trans ha.2⟩
    · intro b hb; rw [Finset.mem_filter] at hb
      exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib_ne b.1 b.2).trans hb.2⟩,
        Subtype.ext rfl⟩

private lemma card_genSeqsOfMultVec_mul_eq (m : ℕ) :
    ∀ (u : ℕ) (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
      (s : Fin m → ℕ), IsMultCountVec m (Fintype.card ι) u s →
      (genSeqsOfMultVec m ι α s).card *
          (∏ i : Fin m, (s i).factorial * ((i.1 + 1).factorial) ^ (s i)) =
        (Fintype.card ι).factorial * (Fintype.card α).descFactorial u := by
  intro u; induction u with
  | zero =>
    intro ι α _ _ _ _ s ⟨hsum0, htot⟩
    have hs0 : ∀ i : Fin m, s i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum0)
    have hcard_ι : Fintype.card ι = 0 := by rw [← htot]; simp [hs0]
    have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard_ι
    have hS : genSeqsOfMultVec m ι α s = Finset.univ := by
      ext w; simp only [genSeqsOfMultVec, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext i; rw [hs0 i]; change (Finset.univ.filter _).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; have hemp : (Finset.univ.filter (fun idx : ι ↦ w idx = a)).card = 0 := by simp
      omega
    rw [hS, Finset.card_univ, Fintype.card_fun, hcard_ι, pow_zero]; simp [hs0]
  | succ u ih =>
    intro ι α _ _ _ _ s ⟨hsum_u, htot⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin m, s i ≠ 0)
    set k₀ := s i₀; have hk₀ : 1 ≤ k₀ := Nat.one_le_iff_ne_zero.mpr hi₀; set r := i₀.1 + 1
    have hr_le : r ≤ Fintype.card ι := (Nat.le_mul_of_pos_right r hk₀).trans
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans_eq htot)
    rcases Nat.eq_zero_or_pos (Fintype.card α) with hM0 | hMpos
    · have _ : IsEmpty α := Fintype.card_eq_zero_iff.mp hM0
      have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      have hempty : genSeqsOfMultVec m ι α s = ∅ := by
        ext w; exact isEmptyElim (w (Classical.arbitrary ι))
      rw [hempty, Finset.card_empty, zero_mul, hM0, Nat.zero_descFactorial_succ, mul_zero]
    · set s' : Fin m → ℕ := Function.update s i₀ (k₀ - 1)
      have hs'_u : ∑ i : Fin m, s' i = u := by
        have h1 := (Finset.add_sum_erase Finset.univ s' (Finset.mem_univ i₀)).symm
        have h2 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, s' i = ∑ i ∈ Finset.univ.erase i₀, s i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        rw [h1, show s' i₀ = k₀ - 1 from Function.update_self i₀ (k₀ - 1) s, her]
        change k₀ + _ = _ at h2; omega
      have hs'_n : ∑ i : Fin m, (i.1 + 1) * s' i = Fintype.card ι - r := by
        have h1 := (Finset.add_sum_erase Finset.univ
          (fun i : Fin m ↦ (i.1 + 1) * s' i) (Finset.mem_univ i₀)).symm
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i : Fin m ↦ (i.1 + 1) * s i) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, (i.1 + 1) * s' i =
            ∑ i ∈ Finset.univ.erase i₀, (i.1 + 1) * s i := Finset.sum_congr rfl fun i hi ↦
          congrArg ((i.1 + 1) * ·) (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
        have hmul : r * k₀ = r * (k₀ - 1) + r := by
          conv_lhs => rw [show k₀ = k₀ - 1 + 1 by omega, mul_add, mul_one]
        rw [h1, show (i₀.1 + 1) * s' i₀ = r * (k₀ - 1) by simp [s', r], her]
        change r * k₀ + _ = _ at h2; omega
      let P : Finset ((ι → α) × α) := (Finset.univ : Finset ((ι → α) × α)).filter (fun p ↦
        p.1 ∈ genSeqsOfMultVec m ι α s ∧
          (Finset.univ.filter (fun idx : ι ↦ p.1 idx = p.2)).card = r)
      have hP_card1 : P.card = (genSeqsOfMultVec m ι α s).card * k₀ := by
        have hP_eq : P = (genSeqsOfMultVec m ι α s).biUnion (fun w ↦
            (Finset.univ.filter (fun a : α ↦
              (Finset.univ.filter (fun idx : ι ↦ w idx = a)).card = r)).image
                (fun a ↦ (w, a))) := by ext ⟨w, a⟩; simp [P, Finset.mem_biUnion, Finset.mem_image]
        rw [hP_eq, Finset.card_biUnion]
        · have hconst : ∀ w ∈ genSeqsOfMultVec m ι α s,
              ((Finset.univ.filter (fun a : α ↦
                (Finset.univ.filter (fun idx : ι ↦ w idx = a)).card = r)).image
                (fun a ↦ (w, a))).card = k₀ := fun w hw ↦ by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
            exact congrFun (Finset.mem_filter.mp hw).2 i₀
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        · intro w₁ _ w₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂; exact (Prod.mk.inj heq).1.symm
      let Q := (Finset.univ : Finset α).sigma (fun a₀ ↦
        ((Finset.univ : Finset ι).powersetCard r).sigma (fun B ↦
          genSeqsOfMultVec m {x : ι // x ∉ B} {a : α // a ≠ a₀} s'))
      have hPQ : P.card = Q.card := by
        symm; refine Finset.card_bij
          (fun q _ ↦ (fun x ↦ if hx : x ∈ q.2.1 then q.1 else (q.2.2 ⟨x, hx⟩).1, q.1)) ?_ ?_ ?_
        · rintro ⟨a₀, B, w'⟩ hq
          simp only [Q, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hq
          obtain ⟨hfib, hvec⟩ := genSeqMultVec_extend (m := m) i₀ a₀ B hq.1.2 w'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hvec, (Finset.mem_filter.mp hq.2).2]; funext i; by_cases hi : i = i₀
            · subst hi; simp only [s', Function.update_self]; omega
            · simp [s', hi]
          · dsimp only; rw [hfib, hq.1.2]
        · rintro ⟨a₁, B₁, w₁'⟩ hq₁ ⟨a₂, B₂, w₂'⟩ hq₂ heq
          simp only [Q, Finset.mem_sigma, Finset.mem_univ, true_and,
            Finset.mem_powersetCard] at hq₁ hq₂
          obtain ⟨hw_eq, ha_eq⟩ := Prod.mk.inj heq; subst ha_eq
          obtain ⟨hfib₁, _⟩ := genSeqMultVec_extend (m := m) i₀ a₁ B₁ hq₁.1.2 w₁'
          obtain ⟨hfib₂, _⟩ := genSeqMultVec_extend (m := m) i₀ a₁ B₂ hq₂.1.2 w₂'
          have hB_eq : B₁ = B₂ := by rw [← hfib₁, ← hfib₂, hw_eq]
          subst hB_eq
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun y ↦ ?_))))
          exact Subtype.ext (by simpa [y.2] using congrFun hw_eq y.1)
        · rintro ⟨w, a₀⟩ hp; obtain ⟨_, hws_mem, hfib_r⟩ := Finset.mem_filter.mp hp
          let B : Finset ι := Finset.univ.filter (fun idx : ι ↦ w idx = a₀)
          let w' : {x : ι // x ∉ B} → {a : α // a ≠ a₀} := fun y ↦
            ⟨w y.1, fun hwa ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩)⟩
          have hw_rec : (fun x : ι ↦ if hx : x ∈ B then a₀ else (w' ⟨x, hx⟩).1) = w := by
            funext x; split_ifs with hx
            · exact (Finset.mem_filter.mp hx).2.symm
            · rfl
          obtain ⟨_, hvec⟩ := genSeqMultVec_extend (m := m) i₀ a₀ B hfib_r w'
          rw [hw_rec, (Finset.mem_filter.mp hws_mem).2] at hvec
          have hw'_s : genSeqMultVec m w' = s' := by
            funext i; by_cases hi : i = i₀
            · subst hi; have hi₀' := congrFun hvec i
              simp only [s', Function.update_self] at hi₀' ⊢; omega
            · have hi' := congrFun hvec i
              simp only [s', Function.update_of_ne hi] at hi' ⊢; exact hi'.symm
          refine ⟨⟨a₀, B, w'⟩, ?_, Prod.ext hw_rec rfl⟩
          simp only [Q, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hfib_r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_s⟩⟩
      have hprod_rel : (∏ i : Fin m, (s i).factorial * ((i.1 + 1).factorial) ^ (s i)) =
          k₀ * r.factorial * (∏ i : Fin m, (s' i).factorial * ((i.1 + 1).factorial) ^ (s' i)) := by
        have herase :
            ∏ i ∈ Finset.univ.erase i₀, ((s i).factorial * ((i.1 + 1).factorial) ^ (s i)) =
              ∏ i ∈ Finset.univ.erase i₀, ((s' i).factorial * ((i.1 + 1).factorial) ^ (s' i)) :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [show s' i = s i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), herase]
        have hfac : k₀.factorial = k₀ * (k₀ - 1).factorial := by
          conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, Nat.factorial_succ]
          rw [show (k₀ - 1) + 1 = k₀ by omega]
        have hpow : r.factorial ^ k₀ = r.factorial * r.factorial ^ (k₀ - 1) := by
          conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ']
        change (k₀.factorial * r.factorial ^ k₀) * _ = _
        rw [show s' i₀ = k₀ - 1 from Function.update_self i₀ (k₀ - 1) s, hfac, hpow]; ring
      rw [hprod_rel, ← mul_assoc, ← mul_assoc, ← hP_card1, hPQ]; simp only [Q, Finset.card_sigma]
      have hterm : ∀ a₀ : α, ∀ B ∈ (Finset.univ : Finset ι).powersetCard r,
          (genSeqsOfMultVec m {x : ι // x ∉ B} {a : α // a ≠ a₀} s').card * r.factorial *
              (∏ i : Fin m, (s' i).factorial * ((i.1 + 1).factorial) ^ (s' i)) =
            r.factorial * ((Fintype.card ι - r).factorial *
              (Fintype.card α - 1).descFactorial u) := fun a₀ B hB ↦ by
        have hcard_sub : Fintype.card {x : ι // x ∉ B} = Fintype.card ι - r := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, (Finset.mem_powersetCard.mp hB).2]
        have hcard_a : Fintype.card {a : α // a ≠ a₀} = Fintype.card α - 1 := by
          rw [Fintype.card_of_subtype (Finset.univ.erase a₀) (by simp),
            Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
        have hih := ih {x : ι // x ∉ B} {a : α // a ≠ a₀} s'
          ⟨hs'_u, by rw [hcard_sub]; exact hs'_n⟩
        rw [hcard_sub, hcard_a] at hih
        rw [mul_right_comm _ r.factorial, hih, mul_comm _ r.factorial]
      have hsum_inner : ∀ a₀ : α,
          (∑ B ∈ (Finset.univ : Finset ι).powersetCard r,
            (genSeqsOfMultVec m {x : ι // x ∉ B} {a : α // a ≠ a₀} s').card) * r.factorial *
            (∏ i : Fin m, (s' i).factorial * ((i.1 + 1).factorial) ^ (s' i)) =
          (Fintype.card ι).factorial * (Fintype.card α - 1).descFactorial u := fun a₀ ↦ by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl (hterm a₀), Finset.sum_const,
          Finset.card_powersetCard, Finset.card_univ, smul_eq_mul,
          ← Nat.choose_mul_factorial_mul_factorial hr_le]
        ring
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl (fun a₀ _ ↦ hsum_inner a₀),
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hdesc : Fintype.card α * (Fintype.card α - 1).descFactorial u =
          (Fintype.card α).descFactorial (u + 1) := by
        conv_rhs => rw [show Fintype.card α = (Fintype.card α - 1) + 1 by omega]
        rw [Nat.succ_descFactorial_succ, show (Fintype.card α - 1) + 1 = Fintype.card α by omega]
      rw [← hdesc]; ring

/-- **Exact Fiber-Multiplicity Sequence Enumeration**: for any finite alphabet `α` and
`IsMultCountVec n n u s`, `|seqsOfMultVec α s| * ∏ i, s_i! ((i + 1)!)^{s_i} = n! * (|α|)_u`. -/
theorem card_seqsOfMultVec_mul_eq (α : Type*) [Fintype α] [DecidableEq α] {n u : ℕ}
    {s : Fin n → ℕ} (hs : IsMultCountVec n n u s) :
    (seqsOfMultVec α s).card * (∏ i : Fin n, (s i).factorial * ((i.1 + 1).factorial) ^ (s i)) =
      n.factorial * (Fintype.card α).descFactorial u := by
  have h := card_genSeqsOfMultVec_mul_eq n u (Fin n) α s (by simpa [Fintype.card_fin] using hs)
  rw [Fintype.card_fin] at h; exact h

/-- Real-valued sequence enumeration formula for `seqsOfMultVec α s`. -/
theorem card_seqsOfMultVec_real (α : Type*) [Fintype α] [DecidableEq α] {n u : ℕ}
    {s : Fin n → ℕ} (hs : IsMultCountVec n n u s) :
    ((seqsOfMultVec α s).card : ℝ) = (n.factorial : ℝ) * ((Fintype.card α).descFactorial u : ℝ) *
      ∏ i : Fin n, 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
  have hnat := congrArg (fun x : ℕ ↦ (x : ℝ)) (card_seqsOfMultVec_mul_eq α hs); push_cast at hnat
  have hpos : (∏ i : Fin n, ((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hinv : (∏ i : Fin n, 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) =
      (∏ i : Fin n, ((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ one_div _
  rw [hinv]; exact (eq_mul_inv_iff_mul_eq₀ hpos).mpr hnat

/-- Descending-factorial form of the `s`-type color Prüfer sequence count. -/
theorem card_colorPruferSeq_of_multVec_descFactorial {k q u : ℕ} {s : Fin (k - 1) → ℕ}
    (hs : IsMultCountVec (k - 1) (k - 1) u s) :
    ((seqsOfMultVec (ColorPruferSymbol k q) s).card : ℝ) =
      ((k - 1).factorial : ℝ) * (((k * (q - 1) + 1).descFactorial u : ℕ) : ℝ) *
        ∏ i : Fin (k - 1), 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
  rw [card_seqsOfMultVec_real (ColorPruferSymbol k q) hs, card_colorPruferSymbol]

/-- Binomial-coefficient form of the `s`-type color Prüfer sequence count. -/
theorem card_colorPruferSeq_of_multVec_choose {k q u : ℕ} {s : Fin (k - 1) → ℕ}
    (hs : IsMultCountVec (k - 1) (k - 1) u s) :
    ((seqsOfMultVec (ColorPruferSymbol k q) s).card : ℝ) =
      ((k - 1).factorial : ℝ) * (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
        ∏ i : Fin (k - 1), 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
  rw [card_colorPruferSeq_of_multVec_descFactorial hs, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

/-- Fiber-multiplicity decomposition of a product weight over all sequences `w : Fin n → α`. -/
theorem sum_prod_fiber_eq_sum_multVec (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) (g : ℕ → ℝ) :
    (∑ w : Fin n → α, ∏ a : α, g ((Finset.univ.filter (fun idx ↦ w idx = a)).card)) =
      ∑ u ∈ Finset.range (n + 1), ∑ s ∈ multCountVecs n n u,
        ((seqsOfMultVec α s).card : ℝ) * (g 0) ^ (Fintype.card α - u) *
          ∏ i : Fin n, (g (i.1 + 1)) ^ (s i) := by
  let S := (Finset.range (n + 1)).sigma (fun u ↦ multCountVecs n n u)
  have huniv : (Finset.univ : Finset (Fin n → α)) = S.biUnion (fun p ↦ seqsOfMultVec α p.2) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_biUnion, S, Finset.mem_sigma, Finset.mem_range,
      mem_multCountVecs, mem_seqsOfMultVec, true_iff]
    refine ⟨⟨(Finset.univ.image w).card, seqMultVec w⟩, ⟨?_, isMultCountVec_seqMultVec w⟩, rfl⟩
    have hle : (Finset.univ.image w).card ≤ n := Finset.card_image_le.trans_eq (by simp)
    dsimp only; omega
  have hdisj : ((S : Finset (Σ _ : ℕ, Fin n → ℕ)) : Set (Σ _ : ℕ, Fin n → ℕ)).PairwiseDisjoint
      (fun p ↦ seqsOfMultVec α p.2) := by
    rintro ⟨u₁, s₁⟩ h₁ ⟨u₂, s₂⟩ h₂ hne
    simp only [Finset.mem_coe, S, Finset.mem_sigma, mem_multCountVecs] at h₁ h₂
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    rw [mem_seqsOfMultVec] at hw₁ hw₂
    obtain rfl : s₁ = s₂ := hw₁.symm.trans hw₂
    obtain rfl : u₁ = u₂ := h₁.2.1.symm.trans h₂.2.1; rfl
  change ∑ w ∈ (Finset.univ : Finset (Fin n → α)), _ = _
  rw [huniv, Finset.sum_biUnion hdisj, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_multCountVecs] at hs
  have hterm : ∀ w ∈ seqsOfMultVec α s,
      (∏ a : α, g ((Finset.univ.filter (fun idx ↦ w idx = a)).card)) =
        (g 0) ^ (Fintype.card α - u) * ∏ i : Fin n, (g (i.1 + 1)) ^ (s i) := fun w hw ↦ by
    rw [mem_seqsOfMultVec] at hw
    let fib (a : α) := Finset.univ.filter (fun idx : Fin n ↦ w idx = a)
    have himg_card : (Finset.univ.image w).card = u :=
      ((hw ▸ (isMultCountVec_seqMultVec w).1) : ∑ i, s i = _).symm.trans hs.1
    rw [← Finset.prod_compl_mul_prod (Finset.univ.image w) (fun a ↦ g (fib a).card)]
    have h0 : (∏ a ∈ (Finset.univ.image w)ᶜ, g (fib a).card) = (g 0) ^ (Fintype.card α - u) := by
      have hcz : ∀ a ∈ (Finset.univ.image w)ᶜ, g (fib a).card = g 0 := fun a ha ↦ by
        dsimp only [fib]
        rw [Finset.filter_eq_empty_iff.mpr fun idx _ h ↦
          (Finset.mem_compl.mp ha) (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, h⟩),
          Finset.card_empty]
      rw [Finset.prod_congr rfl hcz, Finset.prod_const, Finset.card_compl, himg_card]
    obtain ⟨hdisj_b, himg_eq⟩ := image_eq_biUnion_multBucket w
    have hpos_p : (∏ a ∈ Finset.univ.image w, g (fib a).card) =
        ∏ i : Fin n, (g (i.1 + 1)) ^ (s i) := by
      rw [himg_eq, Finset.prod_biUnion hdisj_b]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_congr rfl (fun a ha ↦ congrArg g (Finset.mem_filter.mp ha).2),
        Finset.prod_const, show (Finset.univ.filter _).card = s i by rw [← hw]; rfl]
    rw [h0, hpos_p]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ### 3. Dense Walk Cumulant Limits and Homogeneous Triangle-Tree Polynomial -/

/-- Limiting $k$-th cumulant $\Phi_k^{(q,1)} = t_k^{(q)} V_0^{k (q - 1) + 1}$ of the homogeneous
$Y^{(0,q)}$-walk model in the dense regime. -/
noncomputable def denseWalkCumulantLimitZero (V₀ : ℝ) (k q : ℕ) : ℝ :=
  maxTreeDiagramCount k q * V₀ ^ (k * (q - 1) + 1)

/-- Definitional unfolding of `denseWalkCumulantLimitZero`. -/
theorem denseWalkCumulantLimitZero_def (V₀ : ℝ) (k q : ℕ) :
    denseWalkCumulantLimitZero V₀ k q = maxTreeDiagramCount k q * V₀ ^ (k * (q - 1) + 1) := rfl

/-- Limiting $k$-th cumulant $\Xi_k^{(q,1)}$ of the inhomogeneous $Y^{(1,q)}$-walk model in the
dense regime. -/
noncomputable def denseWalkCumulantLimitOne (V : ℕ → ℝ) (k q : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k * ((k - 1).factorial : ℝ) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
    ∑ u ∈ Finset.range k, (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
      ∑ s ∈ multCountVecs (k - 1) (k - 1) u, (V 1) ^ (k * (q - 1) + 1 - u) *
        ∏ i : Fin (k - 1), (V (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ)

/-- Definitional unfolding of `denseWalkCumulantLimitOne`. -/
theorem denseWalkCumulantLimitOne_def (V : ℕ → ℝ) (k q : ℕ) :
    denseWalkCumulantLimitOne V k q =
      ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k * ((k - 1).factorial : ℝ) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.range k, (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
          ∑ s ∈ multCountVecs (k - 1) (k - 1) u, (V 1) ^ (k * (q - 1) + 1 - u) *
            ∏ i : Fin (k - 1),
              (V (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ) := rfl

/-- For $2 \le k$, the $u = 0$ summand vanishes so the sum ranges over $1 \le u \le k - 1$. -/
theorem denseWalkCumulantLimitOne_eq_sum_Icc (V : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    denseWalkCumulantLimitOne V k q =
      ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k * ((k - 1).factorial : ℝ) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.Icc 1 (k - 1), (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
          ∑ s ∈ multCountVecs (k - 1) (k - 1) u, (V 1) ^ (k * (q - 1) + 1 - u) *
            ∏ i : Fin (k - 1),
              (V (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ) := by
  rw [denseWalkCumulantLimitOne_def]
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), multCountVecs_zero_right (by omega : 1 ≤ k - 1),
    Finset.sum_empty, mul_zero, zero_add]

/-- Weighted color Prüfer sum identity for `denseWalkCumulantLimitOne` ($1 \le k$). -/
theorem mul_denseWalkCumulantLimitOne_eq_sum_colorPruferSeq {k : ℕ} (hk : 1 ≤ k) (V : ℕ → ℝ)
    (q : ℕ) :
    ((k * (q - 1) + 1 : ℕ) : ℝ) * denseWalkCumulantLimitOne V k q =
      (2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k * ∑ w : ColorPruferSeq k q,
        ∏ a : ColorPruferSymbol k q, V ((Finset.univ.filter (fun idx ↦ w idx = a)).card + 1) := by
  set M : ℕ := k * (q - 1) + 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  rw [denseWalkCumulantLimitOne_def, ← mul_assoc, mul_div_cancel₀ _ hM_ne,
    sum_prod_fiber_eq_sum_multVec (ColorPruferSymbol k q) (k - 1) (fun m ↦ V (m + 1)),
    show k - 1 + 1 = k by omega, card_colorPruferSymbol,
    mul_assoc ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_assoc ((k - 1).factorial : ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_multCountVecs] at hs; rw [card_colorPruferSeq_of_multVec_choose hs]
  have hprod : (∏ i : Fin (k - 1),
        1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) *
      (∏ i : Fin (k - 1), V (i.1 + 1 + 1) ^ (s i)) =
      ∏ i : Fin (k - 1),
        (V (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [div_pow]; ring
  rw [← hprod]; dsimp [M]; ring

/-- Constant-moment specialization: if $V_m = V_0$ for all $m \ge 1$, then
$\Xi_k^{(q,1)} = \Phi_k^{(q,1)}$ ($1 \le k$). -/
theorem denseWalkCumulantLimitOne_const {k : ℕ} (hk : 1 ≤ k) (q : ℕ) {V : ℕ → ℝ} {V₀ : ℝ}
    (hV : ∀ m, 1 ≤ m → V m = V₀) :
    denseWalkCumulantLimitOne V k q = denseWalkCumulantLimitZero V₀ k q := by
  set M : ℕ := k * (q - 1) + 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  refine mul_left_cancel₀ hM_ne ?_
  rw [mul_denseWalkCumulantLimitOne_eq_sum_colorPruferSeq hk V q, denseWalkCumulantLimitZero_def,
    maxTreeDiagramCount_def]
  have hconst : ∀ w : ColorPruferSeq k q,
      (∏ a : ColorPruferSymbol k q,
        V ((Finset.univ.filter (fun idx ↦ w idx = a)).card + 1)) = V₀ ^ M := fun w ↦ by
    rw [Finset.prod_congr rfl (fun _ _ ↦ hV _ (by omega)), Finset.prod_const, Finset.card_univ,
      card_colorPruferSymbol]
  rw [Finset.sum_congr rfl (fun w _ ↦ hconst w), Finset.sum_const, Finset.card_univ,
    card_colorPruferSeq, nsmul_eq_mul, Nat.cast_pow,
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    show ((k : ℤ) - 2) = ((k - 1 : ℕ) : ℤ) - 1 by omega, zpow_sub₀ hM_ne, zpow_natCast, zpow_one]
  field_simp [hM_ne]; rfl

private lemma multCountVecs_one_one : multCountVecs 1 1 1 = {fun _ ↦ 1} := by
  ext s; simp only [mem_multCountVecs, isMultCountVec_iff, Fin.sum_univ_one, Fin.val_zero,
    zero_add, one_mul, and_self, Finset.mem_singleton]
  exact ⟨fun hs ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hs, fun h ↦ by rw [h]⟩

/-- First dense cumulant evaluation $\Xi_1^{(q,1)} = V_1^q$ for $1 \le q$. -/
theorem denseWalkCumulantLimitOne_one {q : ℕ} (hq : 1 ≤ q) (V : ℕ → ℝ) :
    denseWalkCumulantLimitOne V 1 q = (V 1) ^ q := by
  have hm0 : multCountVecs 0 0 0 = {Fin.elim0} := by ext s; simp [Subsingleton.elim s Fin.elim0]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [denseWalkCumulantLimitOne_def, show Finset.range 1 = {0} from rfl, Finset.sum_singleton,
    show (1 - 1 : ℕ) = 0 from rfl, hm0, Finset.sum_singleton, Fin.prod_univ_zero,
    show 1 * (q - 1) + 1 = q by omega]
  simp only [pow_zero, one_mul, pow_one, Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right,
    Nat.sub_zero, mul_one, div_self hq_ne]

/-- Second dense cumulant evaluation $\Xi_2^{(q,1)} = 2 q^2 V_1^{2 q - 2} V_2$ for $1 \le q$. -/
theorem denseWalkCumulantLimitOne_two {q : ℕ} (hq : 1 ≤ q) (V : ℕ → ℝ) :
    denseWalkCumulantLimitOne V 2 q = 2 * (q : ℝ) ^ 2 * (V 1) ^ (2 * q - 2) * V 2 := by
  have hM_ne : ((2 * q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [denseWalkCumulantLimitOne_eq_sum_Icc V le_rfl q, show Finset.Icc 1 (2 - 1) = {1} from rfl,
    Finset.sum_singleton, show (2 - 1 : ℕ) = 1 from rfl, multCountVecs_one_one,
    Finset.sum_singleton, Fin.prod_univ_one, show 2 * (q - 1) + 1 - 1 = 2 * q - 2 by omega,
    show 2 * (q - 1) + 1 = 2 * q - 1 by omega, Nat.choose_one_right]
  simp only [Fin.val_zero, zero_add, Nat.factorial_one, Nat.cast_one, pow_one, div_one]
  field_simp [hM_ne]

/-- Homogeneous triangle-tree polynomial $\Theta_k^{(\mathrm{ii})}(s)$ enumerating general
triangle-tree diagrams constructed from $k$ oriented triangles. -/
noncomputable def homogTriangleTreePoly (k : ℕ) (s : ℝ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 k, s ^ u * (6 : ℝ) ^ (k - u) * maxTreeDiagramCount u 3 *
    ∑ σ ∈ multCountVecs k k u,
      (k.factorial : ℝ) / ∏ i : Fin k, (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ))

/-- Definitional unfolding of `homogTriangleTreePoly`. -/
theorem homogTriangleTreePoly_def (k : ℕ) (s : ℝ) :
    homogTriangleTreePoly k s =
      ∑ u ∈ Finset.Icc 1 k, s ^ u * (6 : ℝ) ^ (k - u) * maxTreeDiagramCount u 3 *
        ∑ σ ∈ multCountVecs k k u, (k.factorial : ℝ) /
          ∏ i : Fin k, (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ)) := rfl

/-- Factored form $\Theta_k^{(\mathrm{ii})}(s) = \frac{1}{2} 6^k k! \sum_{u=1}^k s^u
(2 u + 1)^{u - 2} \sum_\sigma \prod_{i=1}^k ((i!)^{s_i} s_i!)^{-1}$. -/
theorem homogTriangleTreePoly_eq_factored (k : ℕ) (s : ℝ) :
    homogTriangleTreePoly k s = (1 / 2 : ℝ) * (6 : ℝ) ^ k * (k.factorial : ℝ) *
      ∑ u ∈ Finset.Icc 1 k, s ^ u * (2 * (u : ℝ) + 1) ^ ((u : ℤ) - 2) *
        ∑ σ ∈ multCountVecs k k u,
          ∏ i : Fin k, 1 / (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ)) := by
  rw [homogTriangleTreePoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hu1, huk⟩ := Finset.mem_Icc.mp hu; rw [maxTreeDiagramCount_three hu1]
  have h6 : (6 : ℝ) ^ (k - u) * ((2 : ℝ) ^ (u - 1) * (3 : ℝ) ^ u) = (1 / 2 : ℝ) * (6 : ℝ) ^ k := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow]
    have h2 : (2 : ℝ) ^ (k - u) * (2 : ℝ) ^ (u - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ k := by
      rw [← pow_add, show k - u + (u - 1) = k - 1 by omega]
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    calc (2 : ℝ) ^ (k - u) * (3 : ℝ) ^ (k - u) * ((2 : ℝ) ^ (u - 1) * (3 : ℝ) ^ u)
        = ((2 : ℝ) ^ (k - u) * (2 : ℝ) ^ (u - 1)) * ((3 : ℝ) ^ (k - u) * (3 : ℝ) ^ u) := by ring
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ k * (3 : ℝ) ^ k) := by
          rw [h2, ← pow_add, Nat.sub_add_cancel huk]; ring
  set T : ℝ := ∑ σ ∈ multCountVecs k k u,
    ∏ i : Fin k, 1 / (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ))
  have hsum_k : (∑ σ ∈ multCountVecs k k u, (k.factorial : ℝ) /
      ∏ i : Fin k, (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ))) =
      (k.factorial : ℝ) * T := by
    dsimp [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by
      simp only [div_eq_mul_inv, one_mul, Finset.prod_inv_distrib]
  rw [hsum_k, show s ^ u * (6 : ℝ) ^ (k - u) *
      ((2 : ℝ) ^ (u - 1) * (3 : ℝ) ^ u * (2 * (u : ℝ) + 1) ^ ((u : ℤ) - 2)) *
      ((k.factorial : ℝ) * T) =
    ((6 : ℝ) ^ (k - u) * ((2 : ℝ) ^ (u - 1) * (3 : ℝ) ^ u)) * (k.factorial : ℝ) *
      (s ^ u * (2 * (u : ℝ) + 1) ^ ((u : ℤ) - 2) * T) by ring, h6]

/-- Single-triangle evaluation $\Theta_1^{(\mathrm{ii})}(s) = s$. -/
theorem homogTriangleTreePoly_one (s : ℝ) : homogTriangleTreePoly 1 s = s := by
  rw [homogTriangleTreePoly_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    multCountVecs_one_one, Finset.sum_singleton, maxTreeDiagramCount_one_left (by omega),
    Fin.prod_univ_one]
  norm_num

private lemma multCountVecs_two_one : multCountVecs 2 2 1 = {![0, 1]} := by
  ext σ; simp only [mem_multCountVecs, isMultCountVec_iff, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Finset.mem_singleton]
  exact ⟨fun ⟨_, _⟩ ↦ funext fun i ↦ by fin_cases i <;> dsimp <;> omega, fun h ↦ by subst h; decide⟩

private lemma multCountVecs_two_two : multCountVecs 2 2 2 = {![2, 0]} := by
  ext σ; simp only [mem_multCountVecs, isMultCountVec_iff, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Finset.mem_singleton]
  exact ⟨fun ⟨_, _⟩ ↦ funext fun i ↦ by fin_cases i <;> dsimp <;> omega, fun h ↦ by subst h; decide⟩

/-- Two-triangle evaluation $\Theta_2^{(\mathrm{ii})}(s) = 18 s^2 + 6 s$. -/
theorem homogTriangleTreePoly_two (s : ℝ) : homogTriangleTreePoly 2 s = 18 * s ^ 2 + 6 * s := by
  rw [homogTriangleTreePoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), multCountVecs_two_one, multCountVecs_two_two,
    Finset.sum_singleton, Finset.sum_singleton, maxTreeDiagramCount_one_left (by omega),
    maxTreeDiagramCount_two_left 3, Fin.prod_univ_two, Fin.prod_univ_two]
  norm_num; ring

/-- Witness showing that replacing $\frac{1}{2} 6^k$ by the prefactor $\frac{1}{3} 6^{u - 1}$
evaluates to $1 / 9 \ne 1 = \Theta_1^{(\mathrm{ii})}(1)$ at $(k, s) = (1, 1)$ and to
$19 / 9 \ne 24 = \Theta_2^{(\mathrm{ii})}(1)$ at $(k, s) = (2, 1)$. -/
theorem printedTrianglePrefactor_ne_homogTriangleTreePoly :
    let printed (k : ℕ) (s : ℝ) : ℝ := ((k.factorial : ℝ) / 3) *
      ∑ u ∈ Finset.Icc 1 k, s ^ u * (6 : ℝ) ^ (u - 1) * (2 * (u : ℝ) + 1) ^ ((u : ℤ) - 2) *
        ∑ σ ∈ multCountVecs k k u,
          ∏ i : Fin k, 1 / (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ))
    printed 1 1 = 1 / 9 ∧ printed 1 1 ≠ homogTriangleTreePoly 1 1 ∧
      printed 2 1 = 19 / 9 ∧ printed 2 1 ≠ homogTriangleTreePoly 2 1 := by
  intro printed
  have hp1 : printed 1 1 = 1 / 9 := by
    dsimp [printed]; rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
      multCountVecs_one_one, Finset.sum_singleton, Fin.prod_univ_one]; norm_num
  have hp2 : printed 2 1 = 19 / 9 := by
    dsimp [printed]; rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      multCountVecs_two_one, multCountVecs_two_two, Finset.sum_singleton, Finset.sum_singleton,
      Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  rw [homogTriangleTreePoly_one, homogTriangleTreePoly_two]
  exact ⟨hp1, by rw [hp1]; norm_num, hp2, by rw [hp2]; norm_num⟩

/-! ### 4. Free-Energy Critical Coupling and Bernoulli Moment Identity -/

/-- Factored representation of $\Phi_k^{(q,1)}$ isolating the exponential growth rate
$(2 q (q - 1) V_0^{q - 1})^k (k + (q - 1)^{-1})^k$ for $2 \le q$. -/
theorem denseWalkCumulantLimitZero_factored (V₀ : ℝ) (k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    denseWalkCumulantLimitZero V₀ k q =
      (2 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1)) ^ k *
        (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) * ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k := by
  rw [denseWalkCumulantLimitZero_def, maxTreeDiagramCount_def]
  set M : ℕ := k * (q - 1) + 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  have hq1_ne : ((q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq; linarith
  have hpowM : ((q : ℝ) - 1) ^ k * ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k = (M : ℝ) ^ k := by
    rw [← mul_pow]
    have hcast : (M : ℝ) = (k : ℝ) * ((q : ℝ) - 1) + 1 := by
      dsimp [M]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; congr 1; field_simp [hq1_ne]
  have hz2 : (2 : ℝ) ^ ((k : ℤ) - 1) = (2 : ℝ) ^ k / 2 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  have hzM : (M : ℝ) ^ ((k : ℤ) - 2) = (M : ℝ) ^ k / (M : ℝ) ^ 2 := by
    rw [show ((k : ℤ) - 2) = (k : ℤ) - (2 : ℕ) from rfl, zpow_sub₀ hM_ne, zpow_natCast,
      zpow_natCast]
  rw [hz2, hzM, show V₀ ^ (k * (q - 1) + 1) = (V₀ ^ (q - 1)) ^ k * V₀ by
    rw [← pow_mul, mul_comm (q - 1) k, pow_succ]]
  calc (2 : ℝ) ^ k / 2 * (q : ℝ) ^ k * ((M : ℝ) ^ k / (M : ℝ) ^ 2) * ((V₀ ^ (q - 1)) ^ k * V₀)
      = (2 : ℝ) ^ k * (q : ℝ) ^ k * (V₀ ^ (q - 1)) ^ k * (M : ℝ) ^ k *
          (V₀ / (2 * (M : ℝ) ^ 2)) := by field_simp [hM_ne]
    _ = (2 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1)) ^ k * (V₀ / (2 * (M : ℝ) ^ 2)) *
          ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k := by
        rw [← hpowM, mul_pow, mul_pow, mul_pow]; ring

/-- Critical coupling $g_0 = (2 e q (q - 1) V_0^{q - 1})^{-1}$ for the $Y^{(0,q)}$-model. -/
noncomputable def criticalCoupling (V₀ : ℝ) (q : ℕ) : ℝ :=
  1 / (2 * Real.exp 1 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1))

/-- Definitional unfolding of `criticalCoupling`. -/
theorem criticalCoupling_def (V₀ : ℝ) (q : ℕ) :
    criticalCoupling V₀ q = 1 / (2 * Real.exp 1 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1)) := rfl

private lemma abs_denseFreeEnergyTerm {V₀ : ℝ} (hV : 0 < V₀) (g : ℝ) (k : ℕ) {q : ℕ}
    (hq : 2 ≤ q) :
    |g ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q| =
      ((|g| * (2 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1))) ^ k / (k.factorial : ℝ)) *
        (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) * ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k := by
  have hq1_pos : 0 < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq; linarith
  rw [denseWalkCumulantLimitZero_factored V₀ k hq]
  have hrhs_nn : 0 ≤ (2 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1)) ^ k *
      (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) *
      ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k := by positivity
  rw [abs_mul, abs_div, abs_pow,
    abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    abs_of_nonneg hrhs_nn, mul_pow |g|]; ring

/-- Sharp convergence up to and including the critical threshold $|g| \le g_0$. -/
theorem summable_denseFreeEnergyTerm_of_le_criticalCoupling {V₀ g : ℝ} {q : ℕ}
    (hV : 0 < V₀) (hq : 2 ≤ q) (hg : |g| ≤ criticalCoupling V₀ q) :
    Summable (fun k : ℕ ↦
      if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q) := by
  refine Summable.of_norm_bounded
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (V₀ * Real.exp 1 / 2)) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : 1 ≤ k := hk; have hk_ne : k ≠ 0 := by omega
    simp only [hk_ne, ↓reduceIte, Real.norm_eq_abs, abs_denseFreeEnergyTerm hV g k hq]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    set A : ℝ := 2 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hcrit : criticalCoupling V₀ q = 1 / (Real.exp 1 * A) := by
      rw [criticalCoupling_def]; dsimp [A]; ring
    have hgA : |g| * A ≤ 1 / Real.exp 1 := calc
      |g| * A ≤ (1 / (Real.exp 1 * A)) * A := by rw [← hcrit]; gcongr
      _ = 1 / Real.exp 1 := by field_simp [hA_pos.ne', (Real.exp_pos 1).ne']
    have hstirl : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have h2pi : 1 ≤ 2 * Real.pi * (k : ℝ) := by
        have := Real.two_le_pi; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; nlinarith
      calc ((k : ℝ) / Real.exp 1) ^ k = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
        _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k :=
            mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr h2pi) (by positivity)
        _ ≤ (k.factorial : ℝ) := Stirling.le_factorial_stirling k
    have hratio : (|g| * A) ^ k / (k.factorial : ℝ) ≤ 1 / (k : ℝ) ^ k := calc
      (|g| * A) ^ k / (k.factorial : ℝ) ≤ (1 / Real.exp 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hgA k) (by positivity) hstirl
      _ = 1 / (k : ℝ) ^ k := by
          rw [div_pow, div_pow, one_pow]; field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
    have hexp : (((k : ℝ) + 1 / ((q : ℝ) - 1)) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have hle1 : ((k : ℝ) + 1 / ((q : ℝ) - 1)) / (k : ℝ) ≤ 1 + 1 / (k : ℝ) := by
        rw [add_div, div_self hk_pos.ne']
        have hinv : 1 / ((q : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hq1_pos.le
        gcongr
      have hle2 : ((k : ℝ) + 1 / ((q : ℝ) - 1)) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) :=
        hle1.trans (by linarith [Real.add_one_le_exp (1 / (k : ℝ))])
      calc (((k : ℝ) + 1 / ((q : ℝ) - 1)) / (k : ℝ)) ^ k
          ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hle2 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
    have hden : V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2) ≤ (V₀ / 2) * (1 / (k : ℝ) ^ 2) := by
      have hM_ge : (k : ℝ) ^ 2 ≤ ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hk_pos.le
        (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right k (by omega)).trans (Nat.le_succ _))) 2
      rw [mul_one_div, div_div]; exact div_le_div_of_nonneg_left hV.le (by positivity) (by linarith)
    change ((|g| * A) ^ k / (k.factorial : ℝ)) * (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) *
        (((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k) ≤ _
    calc ((|g| * A) ^ k / (k.factorial : ℝ)) * (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) *
          (((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k)
        ≤ (1 / (k : ℝ) ^ k) * ((V₀ / 2) * (1 / (k : ℝ) ^ 2)) *
            (((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k) := by gcongr
      _ = (((k : ℝ) + 1 / ((q : ℝ) - 1)) / (k : ℝ)) ^ k *
            ((V₀ / 2) * (1 / (k : ℝ) ^ 2)) := by rw [div_pow]; ring
      _ ≤ Real.exp 1 * ((V₀ / 2) * (1 / (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = V₀ * Real.exp 1 / 2 * (1 / (k : ℝ) ^ 2) := by ring

/-- Subcritical convergence corollary for $|g| < g_0$. -/
theorem summable_denseFreeEnergyTerm_of_lt_criticalCoupling {V₀ g : ℝ} {q : ℕ}
    (hV : 0 < V₀) (hq : 2 ≤ q) (hg : |g| < criticalCoupling V₀ q) :
    Summable (fun k : ℕ ↦
      if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q) :=
  summable_denseFreeEnergyTerm_of_le_criticalCoupling hV hq hg.le

/-- Supercritical divergence for $|g| > g_0$. -/
theorem not_summable_denseFreeEnergyTerm_of_criticalCoupling_lt {V₀ g : ℝ} {q : ℕ}
    (hV : 0 < V₀) (hq : 2 ≤ q) (hg : criticalCoupling V₀ q < |g|) :
    ¬ Summable (fun k : ℕ ↦
      if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q) := by
  intro hf; set f : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q
  have hf0 : Filter.Tendsto (fun k ↦ |f k|) Filter.atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using hf.tendsto_atTop_zero.norm
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  set A : ℝ := 2 * (q : ℝ) * ((q : ℝ) - 1) * V₀ ^ (q - 1)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hcrit : criticalCoupling V₀ q = 1 / (Real.exp 1 * A) := by
    rw [criticalCoupling_def]; dsimp [A]; ring
  have hcrit_pos : 0 < criticalCoupling V₀ q := by rw [hcrit]; positivity
  set r : ℝ := |g| / criticalCoupling V₀ q
  have hr : 1 < r := (one_lt_div hcrit_pos).mpr hg
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hgA : |g| * A = r / Real.exp 1 := by
    dsimp [r]; rw [hcrit]; field_simp [hA_pos.ne', (Real.exp_pos 1).ne']
  set c : ℝ := V₀ / (2 * Real.exp 1 * (q : ℝ) ^ 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hlower : ∀ k : ℕ, 1 ≤ k → c ≤ |f k| * ((k : ℝ) ^ 3 / r ^ k) := fun k hk1 ↦ by
    have hk_ne : k ≠ 0 := by omega
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hstirl_up : (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
      have hant : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
        simpa [show k - 1 + 1 = k by omega] using
          Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
      rw [Stirling.stirlingSeq_one] at hant
      have hle1 := (div_le_iff₀ (by positivity :
        0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)).mp hant
      have hsq_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      calc (k.factorial : ℝ) ≤ (Real.exp 1 / Real.sqrt 2) *
              ((Real.sqrt 2 * Real.sqrt (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := by
            rwa [← Real.sqrt_mul (by positivity) (k : ℝ)]
        _ = Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
            field_simp [(Real.sqrt_pos.mpr two_pos).ne']
        _ ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by gcongr
    have hM_le : ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2 ≤ ((q : ℝ) * (k : ℝ)) ^ 2 := by
      have hsub : k * (q - 1) + k = k * q := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right k (by omega))]
      have hnat : k * (q - 1) + 1 ≤ q * k := by rw [mul_comm q k, ← hsub]; omega
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) 2
    have hpow_k : (k : ℝ) ^ k ≤ ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k :=
      pow_le_pow_left₀ hk_pos.le (le_add_of_nonneg_right (by positivity)) k
    have hfk : |f k| = ((r / Real.exp 1) ^ k / (k.factorial : ℝ)) *
        (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) * ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k := by
      simp only [f, hk_ne, ↓reduceIte, abs_denseFreeEnergyTerm hV g k hq]
      change ((|g| * A) ^ k / (k.factorial : ℝ)) * _ * _ = _; rw [hgA]
    rw [hfk]
    have halg : ∀ x : ℝ, c * (x ^ k / (k : ℝ) ^ 3) =
        ((x / Real.exp 1) ^ k / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)) *
          (V₀ / (2 * ((q : ℝ) * (k : ℝ)) ^ 2)) * (k : ℝ) ^ k := fun x ↦ by
      dsimp [c]; rw [div_pow, div_pow]
      field_simp [hk_pos.ne', (Real.exp_pos 1).ne', (by positivity : (q : ℝ) ≠ 0)]
    have hge : c * (r ^ k / (k : ℝ) ^ 3) ≤ ((r / Real.exp 1) ^ k / (k.factorial : ℝ)) *
        (V₀ / (2 * ((k * (q - 1) + 1 : ℕ) : ℝ) ^ 2)) * ((k : ℝ) + 1 / ((q : ℝ) - 1)) ^ k := by
      rw [halg r]; gcongr
    have hc_id : ∀ x : ℝ, x ≠ 0 → c = (c * (x ^ k / (k : ℝ) ^ 3)) * ((k : ℝ) ^ 3 / x ^ k) :=
      fun x hx ↦ by field_simp [hk_pos.ne', hx]
    rw [hc_id r hr_pos.ne']; exact mul_le_mul_of_nonneg_right hge (by positivity)
  have hprod0 : Filter.Tendsto (fun k : ℕ ↦ |f k| * ((k : ℝ) ^ 3 / r ^ k))
      Filter.atTop (nhds 0) := by
    simpa using hf0.mul (tendsto_pow_const_div_const_pow_of_one_lt 3 hr)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprod0 c hc_pos
  have hlt := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hlt
  linarith [hlower (max N 1) (le_max_right N 1)]

/-- Bernoulli moment expansion: the sum of $p^{|\mathrm{im}(w)|}$ over all sequences
$w : \mathrm{Fin}\,n \to \alpha$ decomposes over $u$ and $s \in \mathrm{multCountVecs}\,n\,n\,u$. -/
theorem sum_pow_card_image_eq_sum_multVec (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ)
    (p : ℝ) :
    (∑ w : Fin n → α, p ^ (Finset.univ.image w).card) =
      ∑ u ∈ Finset.range (n + 1),
        (n.factorial : ℝ) * (u.factorial : ℝ) * (((Fintype.card α).choose u : ℕ) : ℝ) *
          ∑ s ∈ multCountVecs n n u, ∏ i : Fin n,
            p ^ (s i) / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
  let g : ℕ → ℝ := fun m ↦ if m = 0 then 1 else p
  have h1 : ∀ w : Fin n → α, p ^ (Finset.univ.image w).card =
      ∏ a : α, g ((Finset.univ.filter (fun idx ↦ w idx = a)).card) := fun w ↦ by
    rw [← Finset.prod_compl_mul_prod (Finset.univ.image w)
      (fun a ↦ g ((Finset.univ.filter (fun idx ↦ w idx = a)).card))]
    have h0 : ∀ a ∈ (Finset.univ.image w)ᶜ,
        g ((Finset.univ.filter (fun idx ↦ w idx = a)).card) = 1 := fun a ha ↦ by
      have hemp : Finset.univ.filter (fun idx ↦ w idx = a) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun idx _ h ↦
          (Finset.mem_compl.mp ha) (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, h⟩)
      simp [g, hemp]
    have hp : ∀ a ∈ Finset.univ.image w,
        g ((Finset.univ.filter (fun idx ↦ w idx = a)).card) = p := fun a ha ↦ by
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp ha
      have hne : (Finset.univ.filter (fun j : Fin n ↦ w j = w idx)).card ≠ 0 :=
        (Finset.card_pos.mpr ⟨idx, (by simp : idx ∈ Finset.univ.filter (fun j ↦ w j = w idx))⟩).ne'
      simp [g, hne]
    rw [Finset.prod_congr rfl h0, Finset.prod_const_one, one_mul,
      Finset.prod_congr rfl hp, Finset.prod_const]
  rw [Finset.sum_congr rfl (fun w _ ↦ h1 w), sum_prod_fiber_eq_sum_multVec α n g]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_multCountVecs] at hs
  rw [card_seqsOfMultVec_real α hs, Nat.descFactorial_eq_factorial_mul_choose]
  rw [show (g 0) ^ (Fintype.card α - u) = 1 by simp [g], mul_one,
    Finset.prod_congr rfl (fun i _ ↦ show (g (i.1 + 1)) ^ (s i) = p ^ (s i) by simp [g])]
  push_cast
  have hmul : (∏ i : Fin n, 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) *
      (∏ i : Fin n, p ^ (s i)) =
      ∏ i : Fin n, p ^ (s i) / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [← hmul]; ring

end Papers.arxiv_2407_11667
