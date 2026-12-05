module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.TseitinSolutions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Assignment Lifting for Tseitin `p`-Solutions (Lemma 4.12 and Corollary 4.13)

This module constructs the reduced Tseitin system `C' = G'(H', Γ, lam')` on the `2`-connected
subgraph `G' = (G \ Zhat)[B]` and proves:
- **Lemma 4.12 (`lem_piecingTogetherPhiAndSolution`)**: lifting a `p`-solution from `C'` to `C`.
- **Corollary 4.13 (`cor_group_csp_p_solution_with_fixed_assignment`)**: for a `c`-closed family of
  max-degree-`3` graphs and any robustly consistent `f : Z → Γ`, constructing a `p`-solution `Ψ`
  vanishing on all non-robustly consistent assignments with `Ψ(x_{Z, f}) = 1`.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset SimpleGraph

private theorem mem_filter_classical {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ @Finset.filter α p (Classical.decPred p) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (Classical.decPred p) s a

/-- Subgraph `G' = (G \ Zhat)[B]` on the `2`-connected vertex subset `B ⊆ V`. -/
def reducedGraph {V : Type*} (G : SimpleGraph V) (Zhat : Finset G.edgeSet) (B : Finset V) :
    SimpleGraph (B : Set V) :=
  (delGraph G Zhat).induce (B : Set V)

/-- Canonical embedding of edges of `reducedGraph G Zhat B` into `G.edgeSet`. -/
def reducedEdgeEmb {V : Type*} (G : SimpleGraph V) (Zhat : Finset G.edgeSet) (B : Finset V) :
    (reducedGraph G Zhat B).edgeSet ↪ G.edgeSet where
  toFun e :=
    ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => exact G.mem_edgeSet.mpr (delGraph_adj.mp hs).1⟩
  inj' := by
    intro e₁ e₂ h
    apply Subtype.ext
    have hval : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 := congrArg Subtype.val h
    exact (Sym2.map.injective Subtype.val_injective) hval

/-- Every edge of `reducedGraph G Zhat B` embeds outside `Zhat`. -/
theorem reducedEdgeEmb_notMem {V : Type*} {G : SimpleGraph V} {Zhat : Finset G.edgeSet}
    {B : Finset V} (e : (reducedGraph G Zhat B).edgeSet) :
    reducedEdgeEmb G Zhat B e ∉ Zhat := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => exact (delGraph_adj.mp hs).2

/-- Every edge `e ∈ G.edgeSet \ Zhat` lies in the range of `reducedEdgeEmb` when `B` covers
`delGraph G Zhat`. -/
theorem exists_reducedEdgeEmb_of_notMem {V : Type*} {G : SimpleGraph V} {Zhat : Finset G.edgeSet}
    {B : Finset V} (hcov : ∀ u v : V, (delGraph G Zhat).Adj u v → u ∈ B ∧ v ∈ B)
    {e : G.edgeSet} (he : e ∉ Zhat) :
    ∃ e' : (reducedGraph G Zhat B).edgeSet, reducedEdgeEmb G Zhat B e' = e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hadj : (delGraph G Zhat).Adj u v := delGraph_adj.mpr ⟨G.mem_edgeSet.mp hs, he⟩
    obtain ⟨hu, hv⟩ := hcov u v hadj
    exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, Subtype.ext rfl⟩

/-- Induced orientation `H'` of `reducedGraph G Zhat B` from `H` when `B` covers `delGraph`. -/
def reducedOrientation {V : Type*} {G : SimpleGraph V} (H : GraphOrientation G)
    (Zhat : Finset G.edgeSet) (B : Finset V)
    (hcov : ∀ u v : V, (delGraph G Zhat).Adj u v → u ∈ B ∧ v ∈ B) :
    GraphOrientation (reducedGraph G Zhat B) where
  tail e :=
    ⟨H.tail (reducedEdgeEmb G Zhat B e),
      (hcov _ _ (delGraph_adj.mpr ⟨H.adj_tail_head _, by
        have heq : (⟨s(H.tail (reducedEdgeEmb G Zhat B e), H.head (reducedEdgeEmb G Zhat B e)),
            G.mem_edgeSet.mpr (H.adj_tail_head _)⟩ : G.edgeSet) = reducedEdgeEmb G Zhat B e :=
          Subtype.ext (H.mk_eq _)
        rw [heq]; exact reducedEdgeEmb_notMem e⟩)).1⟩
  head e :=
    ⟨H.head (reducedEdgeEmb G Zhat B e),
      (hcov _ _ (delGraph_adj.mpr ⟨H.adj_tail_head _, by
        have heq : (⟨s(H.tail (reducedEdgeEmb G Zhat B e), H.head (reducedEdgeEmb G Zhat B e)),
            G.mem_edgeSet.mpr (H.adj_tail_head _)⟩ : G.edgeSet) = reducedEdgeEmb G Zhat B e :=
          Subtype.ext (H.mk_eq _)
        rw [heq]; exact reducedEdgeEmb_notMem e⟩)).2⟩
  mk_eq e := by
    apply (Sym2.map.injective Subtype.val_injective)
    change s(H.tail (reducedEdgeEmb G Zhat B e), H.head (reducedEdgeEmb G Zhat B e)) =
      (reducedEdgeEmb G Zhat B e).1
    exact H.mk_eq (reducedEdgeEmb G Zhat B e)

/-- Adjusted right-hand side `lam' : B → Γ` for the reduced Tseitin system `C' = G'(H', Γ, lam')`
obtained by fixing `Zhat` to `h : Zhat → Γ` (Section 4.2). -/
noncomputable def reducedRhs {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ) (Zhat : Finset G.edgeSet) (B : Finset V)
    (h : Zhat → Γ) : ↥(B : Set V) → Γ :=
  fun v ↦ lam v.1 * (bdryProd H {v.1} (extendOne Zhat h))⁻¹

/-- Key boundary-splitting identity between `G` and `reducedGraph G Zhat B`:
for any `W' ⊆ B` and `y : G.edgeSet → Γ` agreeing with `h` on `Zhat`,
`bdryProd H' W' (y ∘ emb) * bdryProd H (W'.map val) (extendOne Zhat h)` equals
`bdryProd H (W'.map val) y`. -/
theorem bdryProd_reducedGraph {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) {Zhat : Finset G.edgeSet} {B : Finset V}
    (hcov : ∀ u v : V, (delGraph G Zhat).Adj u v → u ∈ B ∧ v ∈ B)
    (h : Zhat → Γ) (W' : Finset (B : Set V)) {y : G.edgeSet → Γ}
    (hy : ∀ e ∈ Zhat, y e = extendOne Zhat h e) :
    bdryProd (reducedOrientation H Zhat B hcov) W' (y ∘ reducedEdgeEmb G Zhat B) *
      bdryProd H (W'.map ⟨Subtype.val, Subtype.val_injective⟩) (extendOne Zhat h) =
    bdryProd H (W'.map ⟨Subtype.val, Subtype.val_injective⟩) y := by
  classical
  let H' := reducedOrientation H Zhat B hcov
  let emb := reducedEdgeEmb G Zhat B
  let W : Finset V := W'.map ⟨Subtype.val, Subtype.val_injective⟩
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (reducedGraph G Zhat B).edgeSet := Fintype.ofFinite _
  let y_out : G.edgeSet → Γ := fun e ↦ if e ∈ Zhat then 1 else y e
  have hy_split : y = fun e ↦ y_out e * extendOne Zhat h e := by
    funext e
    by_cases he : e ∈ Zhat
    · simp [y_out, he, hy e he]
    · simp [y_out, he, extendOne_of_not_mem h he]
  rw [hy_split, bdryProd_mul]
  congr 1
  rw [bdryProd_eq_prod_zpow, bdryProd_eq_prod_zpow]
  have hsub : ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ e ∉ Zhat),
        y_out e ^ ((if H.tail e ∈ W then (1 : ℤ) else 0) -
          (if H.head e ∈ W then (1 : ℤ) else 0)) =
      ∏ e : G.edgeSet, y_out e ^ ((if H.tail e ∈ W then (1 : ℤ) else 0) -
        (if H.head e ∈ W then (1 : ℤ) else 0)) := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
    have heZ : e ∈ Zhat := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
      exact he
    simp [y_out, heZ]
  rw [← hsub]
  refine Finset.prod_bij (fun e' _ ↦ emb e') ?_ ?_ ?_ ?_
  · intro e' _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reducedEdgeEmb_notMem e'⟩
  · intro e₁ _ e₂ _ heq
    exact emb.injective heq
  · intro e he
    have hnot : e ∉ Zhat := (Finset.mem_filter.mp he).2
    obtain ⟨e', he'⟩ := exists_reducedEdgeEmb_of_notMem hcov hnot
    exact ⟨e', Finset.mem_univ _, he'⟩
  · intro e' _
    have hnot : emb e' ∉ Zhat := reducedEdgeEmb_notMem e'
    have htail : (H'.tail e' ∈ W' ↔ H.tail (emb e') ∈ W) := by
      simp only [W, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ht ↦ ⟨H'.tail e', ht, rfl⟩,
        fun ⟨x, hx, hval⟩ ↦ by
          have : x = H'.tail e' := Subtype.ext hval
          rwa [← this]⟩
    have hhead : (H'.head e' ∈ W' ↔ H.head (emb e') ∈ W) := by
      simp only [W, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hh ↦ ⟨H'.head e', hh, rfl⟩,
        fun ⟨x, hx, hval⟩ ↦ by
          have : x = H'.head e' := Subtype.ext hval
          rwa [← this]⟩
    have hbase : ((fun e ↦ y_out e * extendOne Zhat h e) ∘ reducedEdgeEmb G Zhat B) e' =
        y_out (emb e') := by
      dsimp only [Function.comp_apply, emb]
      rw [extendOne_of_not_mem h hnot, mul_one]
    rw [hbase]
    congr 1
    congr 1
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd (htail.mp h1) h2
      · exact absurd (htail.mpr h2) h1
      · rfl
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hhead.mp h1) h2
      · exact absurd (hhead.mpr h2) h1
      · rfl

/-- Projection of a `Finset G.edgeSet` onto the edges of `reducedGraph G Zhat B`. -/
noncomputable def projReducedEdges {V : Type*} {G : SimpleGraph V}
    (Zhat : Finset G.edgeSet) (B : Finset V) (X : Finset G.edgeSet) :
    Finset (reducedGraph G Zhat B).edgeSet :=
  X.preimage (reducedEdgeEmb G Zhat B) (reducedEdgeEmb G Zhat B).injective.injOn

/-- Membership in `projReducedEdges Zhat B X`. -/
@[simp]
theorem mem_projReducedEdges {V : Type*} {G : SimpleGraph V}
    {Zhat : Finset G.edgeSet} {B : Finset V} {X : Finset G.edgeSet}
    {e' : (reducedGraph G Zhat B).edgeSet} :
    e' ∈ projReducedEdges Zhat B X ↔ reducedEdgeEmb G Zhat B e' ∈ X :=
  Finset.mem_preimage

/-- Cardinality of `projReducedEdges Zhat B X` is at most `X.card`. -/
theorem card_projReducedEdges_le {V : Type*} {G : SimpleGraph V}
    (Zhat : Finset G.edgeSet) (B : Finset V) (X : Finset G.edgeSet) :
    (projReducedEdges Zhat B X).card ≤ X.card := by
  classical
  have hsub : (projReducedEdges Zhat B X).map (reducedEdgeEmb G Zhat B) ⊆ X := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    exact mem_projReducedEdges.mp he'
  simpa using Finset.card_le_card hsub

private theorem partialHom_heq_of_eq {L : Language} {B A : Type*} [L.Structure B] [L.Structure A]
    {S₁ S₂ : Finset B} (hS : S₁ = S₂)
    (f₁ : PartialHom L (B := B) (A := A) S₁) (f₂ : PartialHom L (B := B) (A := A) S₂)
    (heq : ∀ x (h1 : x ∈ S₁) (h2 : x ∈ S₂), f₁ ⟨x, h1⟩ = f₂ ⟨x, h2⟩) : HEq f₁ f₂ := by
  subst hS
  rw [heq_iff_eq]
  ext x
  exact heq x.1 x.2 x.2

/-- **Lemma 4.12 (`lem:piecingTogetherPhiAndSolution`)**:
Given a `2`-connected `G` with `1 ≤ deg ≤ 3`, a subset `Zhat ⊆ E(G)` leaving a `2`-connected
subgraph `G' = reducedGraph G Zhat B` covering `G \ Zhat` (with `1 ≤ deg_{G'} ≤ 3`), and a partial
homomorphism `h : Zhat → Γ` of `C = G(H, Γ, lam)`, any `p`-solution `Φ` of
`L^{k, Γ^[3]}_CSP(C')` (where `C' = G'(H', Γ, lam')`) lifts to a `p`-solution `Ψ` of
`L^{k, Γ^[3]}_CSP(C)` such that:
1. If `f` agrees with `h` on `X ∩ Zhat` and `f|_{E'}` is a partial homomorphism `f'` of `C'` with
   `Φ(x_{X', f'}) = 0`, then `Ψ(x_{X, f}) = 0` (and in fact `Ψ(x_{X, f}) = 0` whenever `f`
   disagrees with `h` on `X ∩ Zhat` or `f|_{E'}` is not a partial homomorphism of `C'`).
2. For every `X ⊆ Zhat` (`|X| ≤ k`) and `f ∈ Hom(C[X], Γ^[3])`, `Ψ(x_{X, f}) = 1` if `f` agrees
   with `h` on `X`, and `Ψ(x_{X, f}) = 0` otherwise. -/
theorem lem_piecingTogetherPhiAndSolution {V Γ : Type*} [Fintype V] [Fintype Γ] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {Zhat : Finset G.edgeSet} {B : Finset V}
    (hcov : ∀ u v : V, (delGraph G Zhat).Adj u v → u ∈ B ∧ v ∈ B)
    (hdeg' : let _ : DecidableRel (reducedGraph G Zhat B).Adj := Classical.decRel _
      ∀ v : (B : Set V), 1 ≤ (reducedGraph G Zhat B).degree v ∧
        (reducedGraph G Zhat B).degree v ≤ 3)
    (h : Zhat → Γ)
    (hh_hom : ∀ v : V, bdryEdges H {v} ⊆ Zhat → bdryProd H {v} (extendOne Zhat h) = lam v)
    {p k : ℕ}
    (Φ : let H' := reducedOrientation H Zhat B hcov
      let lam' := reducedRhs H lam Zhat B h
      let _ : (CosetLang Γ 3).Structure (reducedGraph G Zhat B).edgeSet := tseitinStruct H' lam'
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      CSPVar (CosetLang Γ 3) (reducedGraph G Zhat B).edgeSet Γ k → ℚ)
    (hΦ : let H' := reducedOrientation H Zhat B hcov
      let lam' := reducedRhs H lam Zhat B h
      let _ : (CosetLang Γ 3).Structure (reducedGraph G Zhat B).edgeSet := tseitinStruct H' lam'
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      IsPSolution p (widthKSystem (CosetLang Γ 3) (reducedGraph G Zhat B).edgeSet Γ k) Φ) :
    let H' := reducedOrientation H Zhat B hcov
    let lam' := reducedRhs H lam Zhat B h
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure (reducedGraph G Zhat B).edgeSet := tseitinStruct H' lam'
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    ∃ Ψ : CSPVar (CosetLang Γ 3) G.edgeSet Γ k → ℚ,
      IsPSolution p (widthKSystem (CosetLang Γ 3) G.edgeSet Γ k) Ψ ∧
      (∀ (X : {Z : Finset G.edgeSet // Z.card ≤ k})
        (f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X.1),
        (¬ (∀ e : G.edgeSet, ∀ heX : e ∈ X.1, ∀ heZ : e ∈ Zhat, f ⟨e, heX⟩ = h ⟨e, heZ⟩) →
          Ψ ⟨X, f⟩ = 0) ∧
        (∀ f' : PartialHom (CosetLang Γ 3) (B := (reducedGraph G Zhat B).edgeSet) (A := Γ)
            (projReducedEdges Zhat B X.1),
          (∀ e' : projReducedEdges Zhat B X.1,
            f ⟨reducedEdgeEmb G Zhat B e'.1, mem_projReducedEdges.mp e'.2⟩ = f' e') →
          Φ ⟨⟨projReducedEdges Zhat B X.1, (card_projReducedEdges_le Zhat B X.1).trans X.2⟩,
            f'⟩ = 0 →
          Ψ ⟨X, f⟩ = 0) ∧
        (¬ (∀ v : (B : Set V), bdryEdges H' {v} ⊆ projReducedEdges Zhat B X.1 →
            bdryProd H' {v} (extendOne (projReducedEdges Zhat B X.1)
              (fun e' ↦ f ⟨reducedEdgeEmb G Zhat B e'.1, mem_projReducedEdges.mp e'.2⟩)) =
              lam' v) →
          Ψ ⟨X, f⟩ = 0)) ∧
      (∀ (X : {Z : Finset G.edgeSet // Z.card ≤ k}) (hXZ : X.1 ⊆ Zhat)
        (f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X.1),
        let _ : Decidable (∀ e : X.1, f e = h ⟨e.1, hXZ e.2⟩) := Classical.dec _
        Ψ ⟨X, f⟩ = if ∀ e : X.1, f e = h ⟨e.1, hXZ e.2⟩ then 1 else 0) := by
  classical
  let H' := reducedOrientation H Zhat B hcov
  let lam' := reducedRhs H lam Zhat B h
  let emb := reducedEdgeEmb G Zhat B
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure (reducedGraph G Zhat B).edgeSet := tseitinStruct H' lam'
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  let agreesH {X : Finset G.edgeSet} (f : X → Γ) : Prop :=
    ∀ e : G.edgeSet, ∀ heX : e ∈ X, ∀ heZ : e ∈ Zhat, f ⟨e, heX⟩ = h ⟨e, heZ⟩
  let restrictE' {X : Finset G.edgeSet} (f : X → Γ) : projReducedEdges Zhat B X → Γ :=
    fun e' ↦ f ⟨emb e'.1, mem_projReducedEdges.mp e'.2⟩
  let isHomE' {X : Finset G.edgeSet} (f : X → Γ) : Prop :=
    ∀ v : (B : Set V), bdryEdges H' {v} ⊆ projReducedEdges Zhat B X →
      bdryProd H' {v} (extendOne (projReducedEdges Zhat B X) (restrictE' f)) = lam' v
  let mkHomE' {X : Finset G.edgeSet} (f : X → Γ) (hf : isHomE' f) :
      PartialHom (CosetLang Γ 3) (B := (reducedGraph G Zhat B).edgeSet) (A := Γ)
        (projReducedEdges Zhat B X) :=
    { toFun := restrictE' f
      map_rel' := (partialHom_tseitin_iff H' lam' hdeg' (restrictE' f)).mpr hf }
  let Ψ : CSPVar (CosetLang Γ 3) G.edgeSet Γ k → ℚ := fun v ↦
    if hgood : agreesH v.2 ∧ isHomE' v.2 then
      Φ ⟨⟨projReducedEdges Zhat B v.1.1, (card_projReducedEdges_le Zhat B v.1.1).trans v.1.2⟩,
        mkHomE' v.2 hgood.2⟩
    else 0
  have hΦ_sol : IsWidthKSolution k Φ :=
    (isSolution_widthKSystem_iff k Φ).mp (isPSolution_iff.mp hΦ).1
  -- Key bridge: for any `v ∈ B` with `bdryEdges H {v.1} ⊆ X`, if `f` agrees with `h` on `X ∩ Zhat`,
  -- then `f` satisfies `C_G({v.1})` iff `restrictE' f` satisfies `C_{G'}({v})`.
  have hbdry_v_eq : ∀ {X : Finset G.edgeSet} (f : X → Γ) (_hA : agreesH f) (v : (B : Set V)),
      bdryEdges H {v.1} ⊆ X →
      (bdryEdges H' {v} ⊆ projReducedEdges Zhat B X ∧
        (bdryProd H {v.1} (extendOne X f) = lam v.1 ↔
          bdryProd H' {v} (extendOne (projReducedEdges Zhat B X) (restrictE' f)) = lam' v)) := by
    intro X f hA v hvX
    have hvX' : bdryEdges H' {v} ⊆ projReducedEdges Zhat B X := by
      intro e' he'
      rw [mem_projReducedEdges]
      apply hvX
      rw [bdryEdges_singleton, mem_incEdgeFinset] at he' ⊢
      exact Sym2.mem_map.mpr ⟨v, he', rfl⟩
    refine ⟨hvX', ?_⟩
    let y : G.edgeSet → Γ := fun e ↦ if he : e ∈ Zhat then h ⟨e, he⟩ else extendOne X f e
    have hyZ : ∀ e ∈ Zhat, y e = extendOne Zhat h e := fun e he ↦ by
      simp [y, he, extendOne_of_mem h he]
    have hy_sing : bdryProd H {v.1} y = bdryProd H {v.1} (extendOne X f) := by
      refine bdryProd_congr H {v.1} fun e he ↦ ?_
      by_cases heZ : e ∈ Zhat
      · simp [y, heZ, extendOne_of_mem f (hvX he), hA e (hvX he) heZ]
      · simp [y, heZ]
    have hy_comp : bdryProd H' {v} (y ∘ emb) =
        bdryProd H' {v} (extendOne (projReducedEdges Zhat B X) (restrictE' f)) := by
      refine bdryProd_congr H' {v} fun e' he' ↦ ?_
      have hnot : emb e' ∉ Zhat := reducedEdgeEmb_notMem e'
      have hm : e' ∈ projReducedEdges Zhat B X := hvX' he'
      dsimp only [Function.comp_apply, y]
      rw [dite_eq_right_of_eq_false (eq_false hnot),
        extendOne_of_mem f (mem_projReducedEdges.mp hm),
        extendOne_of_mem (restrictE' f) hm]
    have hsplit := bdryProd_reducedGraph H hcov h {v} hyZ
    have hmap_sing :
        ({v} : Finset (B : Set V)).map ⟨Subtype.val, Subtype.val_injective⟩ = {v.1} := by
      ext x; simp
    rw [hmap_sing, hy_sing, hy_comp] at hsplit
    change bdryProd H {v.1} (extendOne X f) = lam v.1 ↔
      bdryProd H' {v} (extendOne (projReducedEdges Zhat B X) (restrictE' f)) =
        lam v.1 * (bdryProd H {v.1} (extendOne Zhat h))⁻¹
    rw [← hsplit]
    constructor
    · intro heq; rw [← heq]; simp [mul_assoc]
    · intro heq; rw [heq]; simp [mul_assoc]
  have hbdry_out_Zhat : ∀ v : V, v ∉ B → bdryEdges H {v} ⊆ Zhat := by
    intro v hvB e he
    by_contra heZ
    obtain ⟨e', he'⟩ := exists_reducedEdgeEmb_of_notMem hcov heZ
    rw [bdryEdges_singleton, mem_incEdgeFinset, ← he', ← H.mk_eq (emb e'), Sym2.mem_iff] at he
    have hadj : (delGraph G Zhat).Adj (H.tail (emb e')) (H.head (emb e')) :=
      delGraph_adj.mpr ⟨H.adj_tail_head _, by
        have heq : (⟨s(H.tail (emb e'), H.head (emb e')),
            G.mem_edgeSet.mpr (H.adj_tail_head _)⟩ : G.edgeSet) = emb e' :=
          Subtype.ext (H.mk_eq _)
        rw [heq]; exact reducedEdgeEmb_notMem e'⟩
    rcases he with rfl | rfl
    · exact hvB (hcov _ _ hadj).1
    · exact hvB (hcov _ _ hadj).2
  -- Helper: check `IsWidthKSolution k Ψ`.
  have hΨ_sol : IsWidthKSolution k Ψ := by
    rw [isWidthKSolution_iff]
    constructor
    · intro X hX b hb
      dsimp only
      intro g
      let instE : DecidableEq G.edgeSet := inferInstance
      generalize hdec : Classical.decEq (G.edgeSet : Type _) = decE at g ⊢
      obtain rfl : decE = instE := Subsingleton.elim _ _
      by_cases hg : agreesH g ∧ isHomE' g
      · -- Check whether `b ∈ Zhat` or `b ∉ Zhat`.
        by_cases hbZ : b ∈ Zhat
        · -- Case A: `b ∈ Zhat`, so `projReducedEdges` is unchanged by erasing `b`.
          have hproj_eq : projReducedEdges Zhat B (X.erase b) = projReducedEdges Zhat B X := by
            ext e'
            simp only [mem_projReducedEdges, Finset.mem_erase]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ reducedEdgeEmb_notMem e' (heq ▸ hbZ), h⟩⟩
          -- Unique extension `f₀` of `g` to `X` setting `f₀ b = h b`.
          let f₀fun : X → Γ := fun x ↦
            if hx : x.1 = b then h ⟨b, hbZ⟩ else g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          have hf₀_A : agreesH f₀fun := by
            intro e heX heZ
            by_cases heb : e = b
            · subst heb; simp [f₀fun]
            · simp only [f₀fun, heb, ↓reduceDIte]
              exact hg.1 e (Finset.mem_erase.mpr ⟨heb, heX⟩) heZ
          have hf₀_resE' : ∀ e' : projReducedEdges Zhat B X,
              restrictE' f₀fun e' = restrictE' g ⟨e'.1, hproj_eq.symm ▸ e'.2⟩ := by
            intro e'
            have hne : emb e'.1 ≠ b := fun heq ↦ reducedEdgeEmb_notMem e'.1 (heq ▸ hbZ)
            change (if hx : emb e'.1 = b then _ else _) = _
            rw [dite_eq_right_of_eq_false (eq_false hne)]
          have hf₀_H' : isHomE' f₀fun := by
            intro v hv
            have hv' : bdryEdges H' {v} ⊆ projReducedEdges Zhat B (X.erase b) := hproj_eq.symm ▸ hv
            have hcongr : bdryProd H' {v}
                  (extendOne (projReducedEdges Zhat B X) (restrictE' f₀fun)) =
                bdryProd H' {v}
                  (extendOne (projReducedEdges Zhat B (X.erase b)) (restrictE' g)) := by
              refine bdryProd_congr H' {v} fun e' he' ↦ ?_
              rw [extendOne_of_mem _ (hv he'), extendOne_of_mem _ (hv' he')]
              exact hf₀_resE' ⟨e', hv he'⟩
            rw [hcongr]
            exact hg.2 v hv'
          have hf₀_hom : ∀ v : V, bdryEdges H {v} ⊆ X →
              bdryProd H {v} (extendOne X f₀fun) = lam v := by
            intro v hvX
            by_cases hvB : v ∈ B
            · obtain ⟨hv', hiff⟩ := hbdry_v_eq f₀fun hf₀_A ⟨v, hvB⟩ hvX
              exact hiff.mpr (hf₀_H' ⟨v, hvB⟩ hv')
            · have hvZ := hbdry_out_Zhat v hvB
              have hcongr : bdryProd H {v} (extendOne X f₀fun) =
                  bdryProd H {v} (extendOne Zhat h) := by
                refine bdryProd_congr H {v} fun e he ↦ ?_
                rw [extendOne_of_mem _ (hvX he), extendOne_of_mem _ (hvZ he)]
                exact hf₀_A e (hvX he) (hvZ he)
              rw [hcongr]
              exact hh_hom v hvZ
          let f₀ : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X :=
            { toFun := f₀fun, map_rel' := (partialHom_tseitin_iff H lam hdeg f₀fun).mpr hf₀_hom }
          have hf₀_res : f₀.restrict (Finset.erase_subset b X) = g := by
            ext x
            have hne : x.1 ≠ b := (Finset.mem_erase.mp x.2).1
            change (if hx : x.1 = b then _ else _) = g x
            rw [dite_eq_right_of_eq_false (eq_false hne)]
          rw [Finset.sum_eq_single f₀]
          · dsimp only [Ψ]
            have hgood₀ : agreesH f₀ ∧ isHomE' f₀ := ⟨hf₀_A, hf₀_H'⟩
            rw [dite_eq_left_of_eq_true (eq_true hgood₀), dite_eq_left_of_eq_true (eq_true hg)]
            congr 1
            refine Sigma.ext (Subtype.ext hproj_eq.symm) ?_
            exact partialHom_heq_of_eq hproj_eq.symm (mkHomE' f₀ hgood₀.2) (mkHomE' g hg.2)
              fun e' h1 _ ↦ hf₀_resE' ⟨e', h1⟩
          · intro f hf hne
            rw [mem_filter_classical] at hf
            have hres : f.restrict (Finset.erase_subset b X) = g := hf.2
            have hnotA : ¬ agreesH f := by
              intro hAf
              apply hne
              ext x
              change f x = f₀ x
              by_cases hxb : x.1 = b
              · have hx : x = ⟨b, hb⟩ := Subtype.ext hxb
                rw [hx]
                have h1 : f ⟨b, hb⟩ = h ⟨b, hbZ⟩ := hAf b hb hbZ
                have h2 : f₀ ⟨b, hb⟩ = h ⟨b, hbZ⟩ := by simp [f₀, f₀fun]
                exact h1.trans h2.symm
              · have hx' : x.1 ∈ X.erase b := Finset.mem_erase.mpr ⟨hxb, x.2⟩
                have h1 : f x = (f.restrict (Finset.erase_subset b X)) ⟨x.1, hx'⟩ := rfl
                have h2 : f₀ x = (f₀.restrict (Finset.erase_subset b X)) ⟨x.1, hx'⟩ := rfl
                rw [h1, h2, hres, hf₀_res]
            have hnot : ¬ (agreesH f ∧ isHomE' f) := fun h ↦ hnotA h.1
            exact dite_eq_right_of_eq_false (eq_false hnot)
          · intro hnot
            rw [mem_filter_classical] at hnot
            exact (hnot ⟨mem_partialHomFinset f₀, hf₀_res⟩).elim
        · -- Case B: `b ∉ Zhat`, so `b = emb b'` for a unique `b' ∈ projReducedEdges Zhat B X`.
          obtain ⟨b', hb'⟩ := exists_reducedEdgeEmb_of_notMem hcov hbZ
          let X' := projReducedEdges Zhat B X
          have hb'_mem : b' ∈ X' := mem_projReducedEdges.mpr (hb'.symm ▸ hb)
          have hproj_er : projReducedEdges Zhat B (X.erase b) = X'.erase b' := by
            ext e'
            simp only [X', mem_projReducedEdges, Finset.mem_erase]
            exact ⟨fun ⟨hne, hm⟩ ↦ ⟨fun heq ↦ hne (heq ▸ hb'), hm⟩,
              fun ⟨hne, hm⟩ ↦ ⟨fun heq ↦ hne (emb.injective (heq.trans hb'.symm)), hm⟩⟩
          let g'fun : (X'.erase b') → Γ := fun e' ↦
            restrictE' g ⟨e'.1, hproj_er.symm ▸ e'.2⟩
          have hg'_hom : ∀ v : (B : Set V), bdryEdges H' {v} ⊆ X'.erase b' →
              bdryProd H' {v} (extendOne (X'.erase b') g'fun) = lam' v := by
            intro v hv
            have hv' : bdryEdges H' {v} ⊆ projReducedEdges Zhat B (X.erase b) := hproj_er ▸ hv
            have hcongr : bdryProd H' {v} (extendOne (X'.erase b') g'fun) =
                bdryProd H' {v}
                  (extendOne (projReducedEdges Zhat B (X.erase b)) (restrictE' g)) := by
              refine bdryProd_congr H' {v} fun e' he' ↦ ?_
              rw [extendOne_of_mem _ (hv he'), extendOne_of_mem _ (hv' he')]
            rw [hcongr]
            exact hg.2 v hv'
          let g' : PartialHom (CosetLang Γ 3) (B := (reducedGraph G Zhat B).edgeSet) (A := Γ)
              (X'.erase b') :=
            { toFun := g'fun, map_rel' := (partialHom_tseitin_iff H' lam' hdeg' g'fun).mpr hg'_hom }
          have hPhi_eq :
              let _ : DecidablePred (fun f : PartialHom (CosetLang Γ 3)
                  (B := (reducedGraph G Zhat B).edgeSet) (A := Γ) X' ↦
                f.restrict (Finset.erase_subset b' X') = g') := Classical.decPred _
              ∑ f ∈ (partialHomFinset (L := CosetLang Γ 3)
                  (B := (reducedGraph G Zhat B).edgeSet) (A := Γ) X').filter
                  (fun f ↦ f.restrict (Finset.erase_subset b' X') = g'),
                Φ ⟨⟨X', (card_projReducedEdges_le Zhat B X).trans hX⟩, f⟩ =
              Φ ⟨⟨X'.erase b',
                Finset.card_erase_le.trans
                  ((card_projReducedEdges_le Zhat B X).trans hX)⟩, g'⟩ := by
            have hraw := (isWidthKSolution_iff.mp hΦ_sol).1 X'
              ((card_projReducedEdges_le Zhat B X).trans hX) b' hb'_mem
            dsimp only at hraw
            let instE' : DecidableEq (reducedGraph G Zhat B).edgeSet := inferInstance
            generalize hdec' : Classical.decEq (reducedGraph G Zhat B).edgeSet = decE' at hraw
            obtain rfl : decE' = instE' := Subsingleton.elim _ _
            exact hraw g'
          have hX'er_le : (X'.erase b').card ≤ k :=
            Finset.card_erase_le.trans ((card_projReducedEdges_le Zhat B X).trans hX)
          have hrhs : Ψ ⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩ =
              Φ ⟨⟨X'.erase b', hX'er_le⟩, g'⟩ := by
            dsimp only [Ψ]
            rw [dite_eq_left_of_eq_true (eq_true hg)]
            congr 1
            refine Sigma.ext (Subtype.ext hproj_er) ?_
            exact partialHom_heq_of_eq hproj_er (mkHomE' g hg.2) g' fun _ _ _ ↦ rfl
          rw [hrhs, ← hPhi_eq]
          trans (∑ f ∈ ((@Finset.filter _ (fun f ↦ f.restrict (Finset.erase_subset b X) = g)
              (Classical.decPred _)
              (partialHomFinset (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X)).filter
              (fun f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X ↦
                agreesH ⇑f ∧ isHomE' ⇑f)), Ψ ⟨⟨X, hX⟩, f⟩)
          · symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            dsimp only [Ψ]
            split_ifs <;> rfl
          · refine Finset.sum_bij (fun f hf ↦ mkHomE' f (Finset.mem_filter.mp hf).2.2) ?_ ?_ ?_ ?_
            · intro f hf
              obtain ⟨hf1, hgood⟩ := Finset.mem_filter.mp hf
              rw [mem_filter_classical] at hf1
              have hres : f.restrict (Finset.erase_subset b X) = g := hf1.2
              rw [mem_filter_classical]
              refine ⟨mem_partialHomFinset _, ?_⟩
              ext e'
              have hne : emb e'.1 ≠ b := fun heq ↦
                (Finset.mem_erase.mp e'.2).1 (emb.injective (heq.trans hb'.symm))
              have hm : emb e'.1 ∈ X.erase b :=
                Finset.mem_erase.mpr ⟨hne, mem_projReducedEdges.mp (Finset.erase_subset b' X' e'.2)⟩
              change f ⟨emb e'.1, _⟩ = g ⟨emb e'.1, _⟩
              have h1 : f ⟨emb e'.1, Finset.erase_subset b X hm⟩ =
                  (f.restrict (Finset.erase_subset b X)) ⟨emb e'.1, hm⟩ := rfl
              rw [h1, hres]
            · intro f₁ hf₁ f₂ hf₂ heq
              have hf₁' := (Finset.mem_filter.mp hf₁).1
              have hf₂' := (Finset.mem_filter.mp hf₂).1
              rw [mem_filter_classical] at hf₁' hf₂'
              have hr₁ := hf₁'.2
              have hr₂ := hf₂'.2
              ext x
              change f₁ x = f₂ x
              by_cases hxb : x.1 = b
              · have h1 := congrFun (congrArg (fun p ↦ p.toFun) heq) ⟨b', hb'_mem⟩
                change f₁ ⟨emb b', _⟩ = f₂ ⟨emb b', _⟩ at h1
                have hx1 : (⟨emb b', mem_projReducedEdges.mp hb'_mem⟩ : X) = x :=
                  Subtype.ext (hb'.trans hxb.symm)
                rwa [hx1] at h1
              · have hx' : x.1 ∈ X.erase b := Finset.mem_erase.mpr ⟨hxb, x.2⟩
                have h1 : f₁ x = (f₁.restrict (Finset.erase_subset b X)) ⟨x.1, hx'⟩ := rfl
                have h2 : f₂ x = (f₂.restrict (Finset.erase_subset b X)) ⟨x.1, hx'⟩ := rfl
                rw [h1, h2, hr₁, hr₂]
            · intro f' hf'
              rw [mem_filter_classical] at hf'
              have hf'_res : f'.restrict (Finset.erase_subset b' X') = g' := hf'.2
              let ffun : X → Γ := fun x ↦
                if hx : x.1 = b then f' ⟨b', hb'_mem⟩
                else g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
              have hf_A : agreesH ffun := by
                intro e heX heZ
                have hne : e ≠ b := fun heq ↦ hbZ (heq ▸ heZ)
                change (if hx : e = b then _ else _) = h ⟨e, heZ⟩
                rw [dite_eq_right_of_eq_false (eq_false hne)]
                exact hg.1 e (Finset.mem_erase.mpr ⟨hne, heX⟩) heZ
              have hf_resE' : ∀ e' : X', restrictE' ffun e' = f' e' := by
                intro e'
                by_cases heb : e'.1 = b'
                · have heq : emb e'.1 = b := by rw [heb, hb']
                  change (if hx : emb e'.1 = b then _ else _) = f' e'
                  rw [dite_eq_left_of_eq_true (eq_true heq)]
                  congr 1; exact Subtype.ext heb.symm
                · have hne : emb e'.1 ≠ b := fun h ↦ heb (emb.injective (h.trans hb'.symm))
                  change (if hx : emb e'.1 = b then _ else _) = f' e'
                  rw [dite_eq_right_of_eq_false (eq_false hne)]
                  have he'_er : e'.1 ∈ X'.erase b' := Finset.mem_erase.mpr ⟨heb, e'.2⟩
                  have h1 : g ⟨emb e'.1, Finset.mem_erase.mpr ⟨hne, mem_projReducedEdges.mp e'.2⟩⟩ =
                      g' ⟨e'.1, he'_er⟩ := rfl
                  rw [h1, ← hf'_res]
                  rfl
              have hf_H' : isHomE' ffun := by
                intro v hv
                have hcongr : bdryProd H' {v} (extendOne X' (restrictE' ffun)) =
                    bdryProd H' {v} (extendOne X' f') := by
                  refine bdryProd_congr H' {v} fun e' he' ↦ ?_
                  rw [extendOne_of_mem _ (hv he'), extendOne_of_mem _ (hv he')]
                  exact hf_resE' ⟨e', hv he'⟩
                rw [hcongr]
                exact (partialHom_tseitin_iff H' lam' hdeg' f').mp f'.map_rel' v hv
              have hf_hom : ∀ v : V, bdryEdges H {v} ⊆ X →
                  bdryProd H {v} (extendOne X ffun) = lam v := by
                intro v hvX
                by_cases hvB : v ∈ B
                · obtain ⟨hv', hiff⟩ := hbdry_v_eq ffun hf_A ⟨v, hvB⟩ hvX
                  exact hiff.mpr (hf_H' ⟨v, hvB⟩ hv')
                · have hvZ := hbdry_out_Zhat v hvB
                  have hcongr : bdryProd H {v} (extendOne X ffun) =
                      bdryProd H {v} (extendOne Zhat h) := by
                    refine bdryProd_congr H {v} fun e he ↦ ?_
                    rw [extendOne_of_mem _ (hvX he), extendOne_of_mem _ (hvZ he)]
                    exact hf_A e (hvX he) (hvZ he)
                  rw [hcongr]
                  exact hh_hom v hvZ
              let f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X :=
                { toFun := ffun, map_rel' := (partialHom_tseitin_iff H lam hdeg ffun).mpr hf_hom }
              have hf_res : f.restrict (Finset.erase_subset b X) = g := by
                ext x
                have hne : x.1 ≠ b := (Finset.mem_erase.mp x.2).1
                change (if hx : x.1 = b then _ else _) = g x
                rw [dite_eq_right_of_eq_false (eq_false hne)]
              refine ⟨f, Finset.mem_filter.mpr ⟨?_, ⟨hf_A, hf_H'⟩⟩, ?_⟩
              · rw [mem_filter_classical]; exact ⟨mem_partialHomFinset f, hf_res⟩
              · ext e'; exact hf_resE' e'
            · intro f hf
              dsimp only [Ψ]
              rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp hf).2)]
      · -- If `g` fails `agreesH ∧ isHomE'`, then every extension `f` of `g` also fails it.
        dsimp only [Ψ]
        rw [dite_eq_right_of_eq_false (eq_false hg)]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        rw [mem_filter_classical] at hf
        have hres : f.restrict (Finset.erase_subset b X) = g := hf.2
        have hnot : ¬ (agreesH f ∧ isHomE' f) := by
          rintro ⟨hAf, hHf⟩
          apply hg
          refine ⟨fun e heX heZ ↦ ?_, fun v hv ↦ ?_⟩
          · have h1 : g ⟨e, heX⟩ = f ⟨e, Finset.erase_subset b X heX⟩ := by rw [← hres]; rfl
            rw [h1]; exact hAf e (Finset.erase_subset b X heX) heZ
          · have hsub : projReducedEdges Zhat B (X.erase b) ⊆ projReducedEdges Zhat B X := by
              intro e' he'
              exact mem_projReducedEdges.mpr (Finset.erase_subset b X (mem_projReducedEdges.mp he'))
            have hcongr : bdryProd H' {v} (extendOne (projReducedEdges Zhat B (X.erase b))
                  (restrictE' g)) =
                bdryProd H' {v} (extendOne (projReducedEdges Zhat B X) (restrictE' f)) := by
              refine bdryProd_congr H' {v} fun e' he' ↦ ?_
              rw [extendOne_of_mem _ (hv he'), extendOne_of_mem _ (hsub (hv he'))]
              change g ⟨emb e', _⟩ = f ⟨emb e', _⟩
              rw [← hres]; rfl
            rw [hcongr]
            exact hHf v (hv.trans hsub)
        exact dite_eq_right_of_eq_false (eq_false hnot)
    · -- Equation (L2) on `∅`:
      have huniq : partialHomFinset (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ) ∅ =
          {PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)} := by
        ext f; simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
        ext x; exact (Finset.notMem_empty _ x.2).elim
      have huniq' : partialHomFinset (L := CosetLang Γ 3)
            (B := (reducedGraph G Zhat B).edgeSet) (A := Γ) ∅ =
          {PartialHom.empty (L := CosetLang Γ 3)
            (B := (reducedGraph G Zhat B).edgeSet) (A := Γ)} := by
        ext f; simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
        ext x; exact (Finset.notMem_empty _ x.2).elim
      have hproj0 : projReducedEdges Zhat B ∅ = ∅ := by
        ext e'; rw [mem_projReducedEdges]; simp
      have hgood0 : agreesH (PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)) ∧
          isHomE' (PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)) := by
        refine ⟨fun e heX _ ↦ (Finset.notMem_empty _ heX).elim, fun v hv ↦ ?_⟩
        rw [hproj0] at hv
        have hd1 : 1 ≤ (reducedGraph G Zhat B).degree v := by convert (hdeg' v).1
        have hcard : (incEdgeFinset (reducedGraph G Zhat B) v).card =
            (reducedGraph G Zhat B).degree v := card_incEdgeFinset _ v
        have hpos : 0 < (incEdgeFinset (reducedGraph G Zhat B) v).card := by
          rw [hcard]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by convert hd1)
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
        rw [← bdryEdges_singleton H' v] at he'
        exact (Finset.notMem_empty _ (hv he')).elim
      rw [huniq, Finset.sum_singleton]
      dsimp only [Ψ]
      rw [dite_eq_left_of_eq_true (eq_true hgood0)]
      have hL2 := (isWidthKSolution_iff.mp hΦ_sol).2
      rw [huniq', Finset.sum_singleton] at hL2
      rw [← hL2]
      congr 1
      refine Sigma.ext (Subtype.ext hproj0) ?_
      exact partialHom_heq_of_eq hproj0 _ _ fun e' h1 _ ↦
        (Finset.notMem_empty _ (hproj0 ▸ h1)).elim
  have hPhi_empty : Φ ⟨⟨∅, Nat.zero_le k⟩,
      PartialHom.empty (L := CosetLang Γ 3) (B := (reducedGraph G Zhat B).edgeSet) (A := Γ)⟩ =
      1 := by
    have huniq' : partialHomFinset (L := CosetLang Γ 3)
          (B := (reducedGraph G Zhat B).edgeSet) (A := Γ) ∅ =
        {PartialHom.empty (L := CosetLang Γ 3)
          (B := (reducedGraph G Zhat B).edgeSet) (A := Γ)} := by
      ext f; simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
      ext x; exact (Finset.notMem_empty _ x.2).elim
    have hL2 := (isWidthKSolution_iff.mp hΦ_sol).2
    rw [huniq', Finset.sum_singleton] at hL2
    exact hL2
  refine ⟨Ψ, isPSolution_iff.mpr ⟨(isSolution_widthKSystem_iff k Ψ).mpr hΨ_sol, fun v ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [Ψ]
    by_cases hv : agreesH v.2 ∧ isHomE' v.2
    · rw [dite_eq_left_of_eq_true (eq_true hv)]
      exact (isPSolution_iff.mp hΦ).2 _
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      exact Or.inl rfl
  · intro X f
    refine ⟨fun hnotA ↦ ?_, fun f' heq hzero ↦ ?_, fun hnotH ↦ ?_⟩
    · exact dite_eq_right_of_eq_false (eq_false fun h ↦ hnotA h.1)
    · dsimp only [Ψ]
      by_cases hgood : agreesH f ∧ isHomE' f
      · rw [dite_eq_left_of_eq_true (eq_true hgood)]
        have hmk : mkHomE' f hgood.2 = f' := by ext e'; exact heq e'
        rw [hmk]; exact hzero
      · exact dite_eq_right_of_eq_false (eq_false hgood)
    · exact dite_eq_right_of_eq_false (eq_false fun h ↦ hnotH h.2)
  · intro X hXZ f
    dsimp only
    have hproj0 : projReducedEdges Zhat B X.1 = ∅ := by
      ext e'
      simp only [mem_projReducedEdges, Finset.notMem_empty, iff_false]
      exact fun hm ↦ reducedEdgeEmb_notMem e' (hXZ hm)
    have hisH : isHomE' f := by
      intro v hv
      rw [hproj0] at hv
      have hd1 : 1 ≤ (reducedGraph G Zhat B).degree v := by convert (hdeg' v).1
      have hcard : (incEdgeFinset (reducedGraph G Zhat B) v).card =
          (reducedGraph G Zhat B).degree v := card_incEdgeFinset _ v
      have hpos : 0 < (incEdgeFinset (reducedGraph G Zhat B) v).card := by
        rw [hcard]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by convert hd1)
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
      rw [← bdryEdges_singleton H' v] at he'
      exact (Finset.notMem_empty _ (hv he')).elim
    split_ifs with hA
    · have hAf : agreesH f := fun e heX _ ↦ hA ⟨e, heX⟩
      dsimp only [Ψ]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hAf, hisH⟩), ← hPhi_empty]
      congr 1
      refine Sigma.ext (Subtype.ext hproj0) ?_
      exact partialHom_heq_of_eq hproj0 _ _ fun e' h1 _ ↦
        (Finset.notMem_empty _ (hproj0 ▸ h1)).elim
    · have hnotA : ¬ agreesH f := fun hAf ↦ hA fun e ↦ hAf e.1 e.2 (hXZ e.2)
      exact dite_eq_right_of_eq_false (eq_false fun hc ↦ hnotA hc.1)

/-- Single-graph closure inheritance: if `G` satisfies `IsClosedWithSlack G c 0` (`c > 0`) and
`Zhat` leaves a `2`-connected vertex subset `B` covering `delGraph G Zhat`, then
`reducedGraph G Zhat B` satisfies `IsClosedWithSlack (reducedGraph G Zhat B) c (c * |Zhat|)`. -/
private theorem isClosedWithSlack_reducedGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : ℝ} (hc : 0 < c) (hclosed : IsClosedWithSlack G c 0)
    {Zhat : Finset G.edgeSet} {B : Finset V}
    (hcov : ∀ u v : V, (delGraph G Zhat).Adj u v → u ∈ B ∧ v ∈ B) :
    IsClosedWithSlack (reducedGraph G Zhat B) c (c * (Zhat.card : ℝ)) := by
  classical
  let G' := reducedGraph G Zhat B
  let Zsym : Finset (Sym2 V) := Zhat.image Subtype.val
  let mapE : Sym2 (B : Set V) → Sym2 V := Sym2.map Subtype.val
  have hmapE_inj : Function.Injective mapE := Sym2.map.injective Subtype.val_injective
  have hZsym_sub : Zsym ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr e'.2
  have hZsym_card : Zsym.card = Zhat.card :=
    Finset.card_image_of_injective Zhat Subtype.val_injective
  have hmapE_mem : ∀ e : Sym2 (B : Set V), e ∈ G'.edgeFinset ↔ mapE e ∈ G.edgeFinset \ Zsym := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
      simp only [mapE, Sym2.map_mk, G', reducedGraph, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj, delGraph_adj, Zsym, Finset.mem_image]
      constructor
      · rintro ⟨hadj, hnot⟩
        exact ⟨hadj, fun ⟨e', he', heq⟩ ↦ hnot
          ((show e' = ⟨s(u.1, v.1), G.mem_edgeSet.mpr hadj⟩ from Subtype.ext heq) ▸ he')⟩
      · rintro ⟨hadj, hnot⟩
        exact ⟨hadj, fun hZ ↦ hnot ⟨⟨s(u.1, v.1), G.mem_edgeSet.mpr hadj⟩, hZ, rfl⟩⟩
  rw [isClosedWithSlack_iff]
  dsimp only
  intro X hX
  let X' : Finset (Sym2 V) := X.image mapE ∪ Zsym
  have hX'_sub : X' ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with himg | hsh
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp himg
      exact (Finset.mem_sdiff.mp ((hmapE_mem e₀).mp (hX he₀))).1
    · exact hZsym_sub hsh
  obtain ⟨X'hat, hX'sub, hX'hat_sub, hX'hat_card, hleaves⟩ :=
    (isClosedWithSlack_iff.mp hclosed) X' hX'_sub
  let Xhat : Finset (Sym2 (B : Set V)) := G'.edgeFinset.filter fun e ↦ mapE e ∈ X'hat
  have hX_sub_Xhat : X ⊆ Xhat := fun e he ↦ Finset.mem_filter.mpr
    ⟨hX he, hX'sub (Finset.mem_union_left _ (Finset.mem_image_of_mem mapE he))⟩
  have hXhat_sub : Xhat ⊆ G'.edgeFinset := Finset.filter_subset _ _
  have hXhat_card : (Xhat.card : ℝ) ≤ c * (X.card : ℝ) + c * (Zhat.card : ℝ) := by
    have hXhat_le : Xhat.card ≤ X'hat.card :=
      Finset.card_le_card_of_injOn mapE (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ hmapE_inj h)
    have hX'_le : X'.card ≤ X.card + Zhat.card := by
      have := (Finset.card_union_le (X.image mapE) Zsym).trans
        (Nat.add_le_add_right Finset.card_image_le _)
      rwa [hZsym_card] at this
    have h1 : (Xhat.card : ℝ) ≤ (X'hat.card : ℝ) := Nat.cast_le.mpr hXhat_le
    have h2 : (X'.card : ℝ) ≤ (X.card : ℝ) + (Zhat.card : ℝ) := by exact_mod_cast hX'_le
    have h3 : c * (X'.card : ℝ) ≤ c * ((X.card : ℝ) + (Zhat.card : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  refine ⟨Xhat, hX_sub_Xhat, hXhat_sub, hXhat_card, leavesEmptyOrTwoConnected_iff.mpr ?_⟩
  rcases leavesEmptyOrTwoConnected_iff.mp hleaves with hemp | ⟨B₂, hB₂_ne, hB₂_2conn, hB₂_cov⟩
  · left
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    let instS : DecidableEq (Sym2 (B : Set V)) := inferInstance
    generalize hdecS : @Sym2.instDecidableEq (B : Set V) (Classical.decEq _) = decS at he
    obtain rfl : decS = instS := Subsingleton.elim _ _
    obtain ⟨heG', henot⟩ := Finset.mem_sdiff.mp he
    have hnotX'hat : mapE e ∉ X'hat := fun hm ↦ henot (Finset.mem_filter.mpr ⟨heG', hm⟩)
    have hnotmem := Finset.eq_empty_iff_forall_notMem.mp hemp (mapE e)
    exact hnotmem ((@Finset.mem_sdiff _ (@Sym2.instDecidableEq V (Classical.decEq V))
      G.edgeFinset X'hat (mapE e)).mpr
      ⟨(Finset.mem_sdiff.mp ((hmapE_mem e).mp heG')).1, hnotX'hat⟩)
  · have hB₂_sub : B₂ ⊆ B := by
      intro u hu
      have hcard3 : 3 ≤ B₂.card := by
        have h := (SimpleGraph.isVertexConnected_iff.mp hB₂_2conn).1
        rw [ENat.card_eq_coe_fintype_card] at h
        have hcard_eq : Fintype.card (B₂ : Set V) = B₂.card := by convert Fintype.card_coe B₂
        rw [hcard_eq] at h
        exact_mod_cast h
      obtain ⟨v, hv, hne⟩ : ∃ v ∈ B₂, v ≠ u := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B₂.card)
        by_cases hau : a = u
        · exact ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩
        · exact ⟨a, ha, hau⟩
      have hconn := (SimpleGraph.isVertexConnected_iff.mp hB₂_2conn).2 (s := ∅) (by simp)
      have hwalk := (hconn ⟨⟨u, hu⟩, by simp⟩ ⟨⟨v, hv⟩, by simp⟩).some
      cases hwalk with
      | nil => exact absurd rfl hne
      | @cons _ w _ hadj _ =>
        have hdel := SimpleGraph.deleteEdges_adj.mp hadj
        have hadjZ : (delGraph G Zhat).Adj u w.1.1 := delGraph_adj.mpr ⟨hdel.1, fun hZ ↦
          hdel.2 (hX'sub (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨s(u, w.1.1), G.mem_edgeSet.mpr hdel.1⟩, hZ, rfl⟩)))⟩
        exact (hcov u w.1.1 hadjZ).1
    let B' : Finset (B : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ B₂
    have hB'_ne : B'.Nonempty := by
      obtain ⟨u, hu⟩ := hB₂_ne
      exact ⟨⟨u, hB₂_sub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    refine Or.inr ⟨B', hB'_ne, ?_, ?_⟩
    · let eiso : ((G.deleteEdges (X'hat : Set (Sym2 V))).induce (B₂ : Set V)) ≃g
          ((G'.deleteEdges (Xhat : Set (Sym2 (B : Set V)))).induce (B' : Set _)) :=
        { toFun := fun x ↦ ⟨⟨x.1, hB₂_sub x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro x y
            change ((G'.deleteEdges (Xhat : Set (Sym2 (B : Set V)))).Adj
                ⟨x.1, hB₂_sub x.2⟩ ⟨y.1, hB₂_sub y.2⟩) ↔
              ((G.deleteEdges (X'hat : Set (Sym2 V))).Adj x.1 y.1)
            rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
            constructor
            · rintro ⟨hG', hnotXhat⟩
              have hadj := (delGraph_adj.mp hG').1
              refine ⟨hadj, fun hX' ↦ hnotXhat ?_⟩
              exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hG', hX'⟩
            · rintro ⟨hadj, hnotX'⟩
              have hG' : G'.Adj ⟨x.1, hB₂_sub x.2⟩ ⟨y.1, hB₂_sub y.2⟩ :=
                delGraph_adj.mpr ⟨hadj, fun hZ ↦
                  hnotX' (hX'sub (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj⟩, hZ, rfl⟩)))⟩
              refine ⟨hG', fun hXhat ↦ hnotX' (Finset.mem_filter.mp hXhat).2⟩ }
      refine SimpleGraph.isVertexConnected_iff.mpr ⟨?_, ?_⟩
      · have h1 := (SimpleGraph.isVertexConnected_iff.mp hB₂_2conn).1
        rwa [← ENat.card_congr eiso.toEquiv]
      · intro s hs x y
        let s₀ : Set (B₂ : Set V) := eiso.symm '' s
        have hs₀ : s₀.encard < 2 := by
          have : s₀.encard = s.encard := eiso.symm.injective.encard_image s
          rwa [this]
        have hpre := (SimpleGraph.isVertexConnected_iff.mp hB₂_2conn).2 hs₀
        have hx₀ : eiso.symm x.1 ∈ s₀ᶜ := fun hm ↦ by
          obtain ⟨z, hz, heqz⟩ := hm
          exact x.2 ((eiso.symm.injective heqz) ▸ hz)
        have hy₀ : eiso.symm y.1 ∈ s₀ᶜ := fun hm ↦ by
          obtain ⟨z, hz, heqz⟩ := hm
          exact y.2 ((eiso.symm.injective heqz) ▸ hz)
        obtain ⟨p⟩ := hpre ⟨eiso.symm x.1, hx₀⟩ ⟨eiso.symm y.1, hy₀⟩
        have hmap : ∀ {a b : (s₀ᶜ : Set _)},
            (((G.deleteEdges (X'hat : Set (Sym2 V))).induce (B₂ : Set V)).induce s₀ᶜ).Walk a b →
            (((G'.deleteEdges (Xhat : Set (Sym2 (B : Set V)))).induce (B' : Set _)).induce
              sᶜ).Reachable
              ⟨eiso a.1, fun hm ↦ a.2 ⟨eiso a.1, hm, eiso.symm_apply_apply a.1⟩⟩
              ⟨eiso b.1, fun hm ↦ b.2 ⟨eiso b.1, hm, eiso.symm_apply_apply b.1⟩⟩ := by
          intro a b w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v _ hadj _ ih =>
            have hadj' : (((G'.deleteEdges (Xhat : Set (Sym2 (B : Set V)))).induce
                (B' : Set _)).induce sᶜ).Adj
                ⟨eiso u.1, fun hm ↦ u.2 ⟨eiso u.1, hm, eiso.symm_apply_apply u.1⟩⟩
                ⟨eiso v.1, fun hm ↦ v.2 ⟨eiso v.1, hm, eiso.symm_apply_apply v.1⟩⟩ :=
              eiso.map_rel_iff.mpr hadj
            exact hadj'.reachable.trans ih
        have hr := hmap p
        convert hr using 1 <;> apply Subtype.ext <;> exact (eiso.apply_symm_apply _).symm
    · intro u v hadj
      have hdel := SimpleGraph.deleteEdges_adj.mp hadj
      have hdelG := delGraph_adj.mp hdel.1
      have hadj' : (G.deleteEdges (X'hat : Set (Sym2 V))).Adj u.1 v.1 :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hdelG.1, fun hX' ↦
          hdel.2 (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hdel.1, hX'⟩)⟩
      obtain ⟨hu, hv⟩ := hB₂_cov u.1 v.1 hadj'
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩

/-- **Corollary 4.13 (`cor:group-csp-p-solution-with-fixed-assignment`)**:
For any `c`-closed family `(G_n)` of max-degree-`3` graphs with `|V(G_n)| → ∞`, any sublinear
`k ∈ o(n)`, and any finite Abelian `p`-group `Γ`, eventually for every orientation `H`, every
`lam : V n → Γ`, every `Z ⊆ E(G_n)` of size `≤ k(|E(G_n)|)`, and every robustly consistent
`f ∈ Hom(G(H, Γ, lam)[Z], Γ^[3])`, the width-`k(|E(G_n)|)` relaxation admits a `p`-solution `Ψ`
such that:
- `Ψ(x_{X, g}) = 0` for all partial homomorphisms `g` that are NOT robustly consistent, and
- `Ψ(x_{Z, f}) = 1` (and `Ψ(x_{Z, f'}) = 0` for all `f' ≠ f`). -/
theorem cor_group_csp_p_solution_with_fixed_assignment {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} (hc_fam : IsCClosedFamily G c)
    (hdeg3 : HasBoundedDegree G 3)
    (hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {k : ℕ → ℕ} (hk : IsSublinear k) {p : ℕ} [Fact p.Prime] (Γ : Type*) [Fintype Γ]
    [CommGroup Γ] (hpG : IsPGroup p Γ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (H : GraphOrientation (G n)) (lam : V n → Γ),
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      let _ : (CosetLang Γ 3).Structure (G n).edgeSet := tseitinStruct H lam
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      ∀ (Z : {S : Finset (G n).edgeSet // S.card ≤ k (G n).edgeFinset.card})
        (f : PartialHom (CosetLang Γ 3) (B := (G n).edgeSet) (A := Γ) Z.1),
        IsRobustlyConsistent H lam f →
        ∃ Ψ : CSPVar (CosetLang Γ 3) (G n).edgeSet Γ (k (G n).edgeFinset.card) → ℚ,
          IsPSolution p (widthKSystem (CosetLang Γ 3) (G n).edgeSet Γ
            (k (G n).edgeFinset.card)) Ψ ∧
          (∀ (X : {S : Finset (G n).edgeSet // S.card ≤ k (G n).edgeFinset.card})
            (g : PartialHom (CosetLang Γ 3) (B := (G n).edgeSet) (A := Γ) X.1),
            ¬ IsRobustlyConsistent H lam g → Ψ ⟨X, g⟩ = 0) ∧
          Ψ ⟨Z, f⟩ = 1 ∧
          (∀ f' : PartialHom (CosetLang Γ 3) (B := (G n).edgeSet) (A := Γ) Z.1,
            f' ≠ f → Ψ ⟨Z, f'⟩ = 0) := by
  classical
  obtain ⟨hc, h2, hcl⟩ := isCClosedFamily_iff.mp hc_fam
  have hdeg3' := hasBoundedDegree_iff.mp hdeg3
  have hε_pos : (0 : ℝ) < 1 / (36 * (c ^ 2 + c + 1)) := by positivity
  obtain ⟨M₀, hM₀⟩ := (isSublinear_iff k).mp hk _ hε_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hgrow.eventually_ge_atTop (max M₀ 36))
  refine ⟨N, fun n hn H lam Z f hf ↦ ?_⟩
  let _ : DecidableEq (V n) := Classical.decEq (V n)
  let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
  let _ : (CosetLang Γ 3).Structure (G n).edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  let kn := k (G n).edgeFinset.card
  have hVn : max M₀ 36 ≤ Fintype.card (V n) := hN n hn
  have hE_ge_V : Fintype.card (V n) ≤ (G n).edgeFinset.card := by
    have hsum := (G n).sum_degrees_eq_twice_card_edges
    have hlb : 2 * Fintype.card (V n) ≤ ∑ v : V n, (G n).degree v := by
      calc 2 * Fintype.card (V n) = ∑ _v : V n, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V n, (G n).degree v := Finset.sum_le_sum fun v _ ↦
            two_le_degree_of_isVertexConnected_two (h2 n) v
    omega
  have hE_le : ((G n).edgeFinset.card : ℝ) ≤ 3 * (Fintype.card (V n) : ℝ) := by
    have hsum := (G n).sum_degrees_eq_twice_card_edges
    have hub : ∑ v : V n, (G n).degree v ≤ 3 * Fintype.card (V n) := by
      calc ∑ v : V n, (G n).degree v ≤ ∑ _v : V n, 3 := Finset.sum_le_sum fun v _ ↦ hdeg3' n v
        _ = 3 * Fintype.card (V n) := by simp [mul_comm]
    have hnat : (G n).edgeFinset.card ≤ 3 * Fintype.card (V n) := by omega
    exact_mod_cast hnat
  have hkn_le : (kn : ℝ) ≤ (Fintype.card (V n) : ℝ) / (12 * (c ^ 2 + c + 1)) := by
    have hkM := hM₀ _ ((le_max_left M₀ 36).trans (hVn.trans hE_ge_V))
    have hmul := mul_le_mul_of_nonneg_left hE_le hε_pos.le
    have hdenom : (0 : ℝ) < c ^ 2 + c + 1 := by positivity
    have hsimp : (1 / (36 * (c ^ 2 + c + 1))) * (3 * (Fintype.card (V n) : ℝ)) =
        (Fintype.card (V n) : ℝ) / (12 * (c ^ 2 + c + 1)) := by field_simp; ring
    linarith
  have hV_ge_36 : (36 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by
    exact_mod_cast (le_max_right M₀ 36).trans hVn
  have hV_div3 : ((Fintype.card (V n) : ℝ) / 3) - 1 < ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
    have hnat : Fintype.card (V n) ≤ 3 * (Fintype.card (V n) / 3) + 2 := by omega
    have hr : (Fintype.card (V n) : ℝ) ≤ 3 * ((Fintype.card (V n) / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith
  have hbound_c2 : (c ^ 2 + c + 1) * (kn : ℝ) ≤ (Fintype.card (V n) : ℝ) / 12 := by
    have hdenom : (0 : ℝ) < c ^ 2 + c + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hkn_le hdenom.le
    have hsimp : (c ^ 2 + c + 1) * ((Fintype.card (V n) : ℝ) / (12 * (c ^ 2 + c + 1))) =
        (Fintype.card (V n) : ℝ) / 12 := by field_simp
    linarith
  -- Step 1: Close `Z` to `Zhat` leaving a `2`-connected subgraph `G' = reducedGraph (G n) Zhat B`.
  let Zsym : Finset (Sym2 (V n)) := Z.1.image Subtype.val
  have hZsym_sub : Zsym ⊆ (G n).edgeFinset := by
    intro e he; obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr e'.2
  have hZsym_card : Zsym.card = Z.1.card := Finset.card_image_of_injective Z.1 Subtype.val_injective
  obtain ⟨Zhat_sym, hZ_sub, hZhat_sub, hZhat_card, hleaves⟩ :=
    (isClosedWithSlack_iff.mp (hcl n)) Zsym hZsym_sub
  let Zhat : Finset (G n).edgeSet :=
    Zhat_sym.preimage Subtype.val Subtype.val_injective.injOn
  have hZZhat : Z.1 ⊆ Zhat := fun e he ↦
    Finset.mem_preimage.mpr (hZ_sub (Finset.mem_image_of_mem Subtype.val he))
  have hZhat_eq_card : Zhat.card = Zhat_sym.card := by
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ Finset.mem_preimage.mp he)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    intro s hs
    exact ⟨⟨s, SimpleGraph.mem_edgeFinset.mp (hZhat_sub hs)⟩, Finset.mem_preimage.mpr hs, rfl⟩
  have hZhat_le_ckn : (Zhat.card : ℝ) ≤ c * (kn : ℝ) := by
    rw [hZhat_eq_card]
    have hZ_le : (Z.1.card : ℝ) ≤ (kn : ℝ) := Nat.cast_le.mpr Z.2
    rw [hZsym_card] at hZhat_card
    nlinarith
  have hZhat_lt_V3 : (Zhat.card : ℝ) < ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
    have hkn0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
    have hc2_0 : (0 : ℝ) ≤ c ^ 2 * (kn : ℝ) := by positivity
    linarith
  have hcZhat_lt_V3 : c * (Zhat.card : ℝ) < ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
    have hkn0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
    have h1 : c * (Zhat.card : ℝ) ≤ c ^ 2 * (kn : ℝ) := by nlinarith
    have hc_0 : (0 : ℝ) ≤ c * (kn : ℝ) := by positivity
    linarith
  have hB_ex : ∃ B : Finset (V n), B.Nonempty ∧
      (((G n).deleteEdges (Zhat_sym : Set (Sym2 (V n)))).induce
        (B : Set (V n))).IsVertexConnected 2 ∧
      ∀ u v : V n, ((G n).deleteEdges (Zhat_sym : Set (Sym2 (V n)))).Adj u v → u ∈ B ∧ v ∈ B := by
    rcases leavesEmptyOrTwoConnected_iff.mp hleaves with hemp | hB
    · exfalso
      have hsub : (G n).edgeFinset ⊆ Zhat_sym := by
        intro e he; by_contra hnot
        have hnm := Finset.eq_empty_iff_forall_notMem.mp hemp e
        rw [Finset.mem_sdiff] at hnm; exact hnm ⟨he, hnot⟩
      have hle := Finset.card_le_card hsub
      have : (Fintype.card (V n) : ℝ) ≤ (Zhat.card : ℝ) := by
        rw [hZhat_eq_card]; exact_mod_cast hE_ge_V.trans hle
      have : ((Fintype.card (V n) / 3 : ℕ) : ℝ) ≤ (Fintype.card (V n) : ℝ) / 3 := by
        have : 3 * (Fintype.card (V n) / 3) ≤ Fintype.card (V n) := Nat.mul_div_le _ 3
        have hr : 3 * ((Fintype.card (V n) / 3 : ℕ) : ℝ) ≤ (Fintype.card (V n) : ℝ) := by
          exact_mod_cast this
        linarith
      linarith
    · exact hB
  obtain ⟨B, _, hB_2conn_sym, hB_cov_sym⟩ := hB_ex
  have hdel_eq : delGraph (G n) Zhat = (G n).deleteEdges (Zhat_sym : Set (Sym2 (V n))) := by
    ext u v
    simp only [delGraph_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe, Zhat, Finset.mem_preimage]
    exact exists_prop
  have hB_2conn : (reducedGraph (G n) Zhat B).IsVertexConnected 2 := by
    simpa only [reducedGraph, hdel_eq] using hB_2conn_sym
  have hcov : ∀ u v : V n, (delGraph (G n) Zhat).Adj u v → u ∈ B ∧ v ∈ B := by
    simpa only [hdel_eq] using hB_cov_sym
  -- Step 2: Extend `f` to robustly consistent `h : Zhat → Γ` (Lemma 4.11).
  obtain ⟨h, hh_rob, hh_res⟩ := lem_fHatCanBeExtended H lam (h2 n) (hcl n) hZZhat hcZhat_lt_V3 hf
  have hdeg : let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      ∀ v : V n, 1 ≤ (G n).degree v ∧ (G n).degree v ≤ 3 := fun v ↦
    ⟨by have := two_le_degree_of_isVertexConnected_two (h2 n) v; omega, hdeg3' n v⟩
  have hh_hom : ∀ v : V n, bdryEdges H {v} ⊆ Zhat → bdryProd H {v} (extendOne Zhat h) = lam v := by
    intro v hv
    have h1 : ({v} : Finset (V n)).card ≤ Fintype.card (V n) / 3 := by simp; omega
    have hh_rob' := isRobustlyConsistent_iff.mp hh_rob
    simpa using hh_rob' {v} h1 hv
  -- Step 3: Check `G' = reducedGraph (G n) Zhat B` has `1 ≤ deg ≤ 3` and small context bound.
  let G' := reducedGraph (G n) Zhat B
  let H' := reducedOrientation H Zhat B hcov
  let lam' := reducedRhs H lam Zhat B h
  have hdeg' : let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
      ∀ v : (B : Set (V n)), 1 ≤ G'.degree v ∧ G'.degree v ≤ 3 := by
    dsimp only
    intro v
    refine ⟨?_, ?_⟩
    · have h2d : 2 ≤ G'.degree v := by convert two_le_degree_of_isVertexConnected_two hB_2conn v
      omega
    have hsub : (G'.neighborFinset v).image Subtype.val ⊆ (G n).neighborFinset v.1 := by
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      have hadj' : G'.Adj v w' := (G'.mem_neighborFinset v w').mp hw'
      exact ((G n).mem_neighborFinset v.1 w'.1).mpr (delGraph_adj.mp hadj').1
    have hle : G'.degree v ≤ (G n).degree v.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact hle.trans (hdeg3' n v.1)
  have hV_sdiff_B : (Finset.univ \ B).card ≤ Zhat.card := by
    rw [hZhat_eq_card]
    exact card_compl_le_of_cover (h2 n) hB_cov_sym
  have hB_card : Fintype.card (V n) ≤ B.card + Zhat.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [Finset.card_univ] at hsum
    omega
  have hB_fintype : Fintype.card (B : Set (V n)) = B.card := Fintype.card_coe B
  have hsmall' : c * (kn : ℝ) + c * (Zhat.card : ℝ) <
      ((Fintype.card (B : Set (V n)) / 3 : ℕ) : ℝ) := by
    have hB_ge : (Fintype.card (V n) : ℝ) * 11 / 12 ≤ (Fintype.card (B : Set (V n)) : ℝ) := by
      have h1 : (Fintype.card (V n) : ℝ) ≤
          (Fintype.card (B : Set (V n)) : ℝ) + (Zhat.card : ℝ) := by
        rw [hB_fintype]; exact_mod_cast hB_card
      have hkn0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
      have hc2_0 : (0 : ℝ) ≤ c ^ 2 * (kn : ℝ) := by positivity
      linarith
    have hB_div3 : ((Fintype.card (B : Set (V n)) : ℝ) / 3) - 1 <
        ((Fintype.card (B : Set (V n)) / 3 : ℕ) : ℝ) := by
      have hnat : Fintype.card (B : Set (V n)) ≤ 3 * (Fintype.card (B : Set (V n)) / 3) + 2 := by
        omega
      have hr : (Fintype.card (B : Set (V n)) : ℝ) ≤
          3 * ((Fintype.card (B : Set (V n)) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    have hkn0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
    have h1 : c * (kn : ℝ) + c * (Zhat.card : ℝ) ≤ (c ^ 2 + c + 1) * (kn : ℝ) := by nlinarith
    linarith
  have hcl' : IsClosedWithSlack G' c (c * (Zhat.card : ℝ)) :=
    isClosedWithSlack_reducedGraph hc (hcl n) hcov
  -- Step 4: Obtain `p`-solution `Φ` on `G'` (Lemma 4.10) and lift to `Ψ` on `G` (Lemma 4.12).
  let _ : (CosetLang Γ 3).Structure G'.edgeSet := tseitinStruct H' lam'
  obtain ⟨Φ, hΦ_psol, hΦ_zero, _⟩ :=
    exists_p_solution_of_isClosedWithSlack hpG H' lam' hB_2conn hdeg' hc hcl' kn hsmall'
  obtain ⟨Ψ, hΨ_psol, hΨ_zero, hΨ_on_Zhat⟩ :=
    lem_piecingTogetherPhiAndSolution H lam hdeg hcov hdeg' h hh_hom Φ hΦ_psol
  refine ⟨Ψ, hΨ_psol, ?_, ?_, ?_⟩
  · -- Show `¬ IsRobustlyConsistent H lam g → Ψ ⟨X, g⟩ = 0` via `W = W_B ⊔ W_out` splitting.
    intro X g hnot_rob
    by_contra hne0
    have hAg : ∀ e : (G n).edgeSet, ∀ heX : e ∈ X.1, ∀ heZ : e ∈ Zhat,
        g ⟨e, heX⟩ = h ⟨e, heZ⟩ := by
      by_contra hnotA; exact hne0 ((hΨ_zero X g).1 hnotA)
    have hisH : ∀ v : (B : Set (V n)), bdryEdges H' {v} ⊆ projReducedEdges Zhat B X.1 →
        bdryProd H' {v} (extendOne (projReducedEdges Zhat B X.1)
          (fun e' ↦ g ⟨reducedEdgeEmb (G n) Zhat B e'.1, mem_projReducedEdges.mp e'.2⟩)) =
          lam' v := by
      by_contra hnotH; exact hne0 ((hΨ_zero X g).2.2 hnotH)
    let X' := projReducedEdges Zhat B X.1
    let g'fun : X' → Γ :=
      fun e' ↦ g ⟨reducedEdgeEmb (G n) Zhat B e'.1, mem_projReducedEdges.mp e'.2⟩
    let g' : PartialHom (CosetLang Γ 3) (B := G'.edgeSet) (A := Γ) X' :=
      { toFun := g'fun, map_rel' := (partialHom_tseitin_iff H' lam' hdeg' g'fun).mpr hisH }
    have hg'_rob : IsRobustlyConsistent H' lam' g' := by
      by_contra hnot'
      have h0 := hΦ_zero ⟨X', (card_projReducedEdges_le Zhat B X.1).trans X.2⟩ g' hnot'
      exact hne0 ((hΨ_zero X g).2.1 g' (fun _ ↦ rfl) h0)
    -- Deduce `IsRobustlyConsistent H lam g`!
    apply hnot_rob
    rw [isRobustlyConsistent_iff]
    intro W hW hbdry
    let y : (G n).edgeSet → Γ := fun e ↦ if he : e ∈ Zhat then h ⟨e, he⟩ else extendOne X.1 g e
    have hyZ : ∀ e ∈ Zhat, y e = extendOne Zhat h e := fun e he ↦ by
      simp [y, he, extendOne_of_mem h he]
    have hbdry_y : bdryProd H W (extendOne X.1 g) = bdryProd H W y := by
      refine bdryProd_congr H W fun e he ↦ ?_
      by_cases heZ : e ∈ Zhat
      · simp [y, heZ, extendOne_of_mem g (hbdry he), hAg e (hbdry he) heZ]
      · simp [y, heZ]
    rw [hbdry_y]
    let WB : Finset (V n) := W ∩ B
    let Wout : Finset (V n) := W \ B
    have hW_split : W = WB ∪ Wout := by ext v; simp only [WB, Wout, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hW_disj : Disjoint WB Wout := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [hW_split, bdryProd_union_disjoint H hW_disj, Finset.prod_union hW_disj]
    congr 1
    · -- Part 1: `WB = W'.map val` on `G'`.
      let W' : Finset (B : Set (V n)) := Finset.univ.filter fun v ↦ v.1 ∈ W
      have hW'_map : W'.map ⟨Subtype.val, Subtype.val_injective⟩ = WB := by
        ext v; simp [W', WB, and_comm]
      have hbdryW' : bdryEdges H' W' ⊆ X' := by
        intro e' he'
        rw [mem_projReducedEdges]
        apply hbdry
        rw [mem_bdryEdges] at he' ⊢
        rcases he' with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact Or.inl ⟨(Finset.mem_filter.mp ht).2,
            fun h' ↦ hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)⟩
        · exact Or.inr ⟨fun h' ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩),
            (Finset.mem_filter.mp hh).2⟩
      have hX'small : c * (X'.card : ℝ) + c * (Zhat.card : ℝ) <
          ((Fintype.card (B : Set (V n)) / 3 : ℕ) : ℝ) := by
        have hle : (X'.card : ℝ) ≤ (kn : ℝ) :=
          Nat.cast_le.mpr ((card_projReducedEdges_le Zhat B X.1).trans X.2)
        nlinarith
      obtain ⟨v₀', hcompl', _⟩ :=
        exists_giantComponent_of_isClosedWithSlack hB_2conn hcl' X' hX'small
      have hW'_card : W'.card ≤ Fintype.card (B : Set (V n)) / 3 := by
        have hK0_gt : Fintype.card (V n) / 3 < (delComp G' X' v₀').card := by
          have hsum' : (Finset.univ \ delComp G' X' v₀').card + (delComp G' X' v₀').card =
              Fintype.card (B : Set (V n)) := by
            rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
          have hZhat_lt_nat : Zhat.card < Fintype.card (V n) / 3 := by exact_mod_cast hZhat_lt_V3
          have hB_ge_nat : Fintype.card (V n) ≤ Fintype.card (B : Set (V n)) + Zhat.card := by
            rwa [hB_fintype]
          have hcompl'_G' : (Finset.univ \ delComp G' X' v₀').card <
              Fintype.card (B : Set (V n)) / 3 := hcompl'
          have hB_le_V : Fintype.card (B : Set (V n)) ≤ Fintype.card (V n) := by
            rw [hB_fintype]; exact Finset.card_le_univ B
          omega
        have hW'_sub : W' ⊆ Finset.univ \ delComp G' X' v₀' := by
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv0 ↦ ?_⟩
          have hKsub : delComp G' X' v₀' ⊆ W' := by
            rw [delComp_eq_iff.mpr (mem_delComp.mp hv0)]
            exact delComp_subset_of_bdry_subset H' hbdryW' hv
          have hle1 := Finset.card_le_card hKsub
          have hle2 : W'.card ≤ W.card := by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hW'_map]
            exact Finset.card_le_card Finset.inter_subset_left
          omega
        exact (Finset.card_le_card hW'_sub).trans hcompl'.le
      have hsat' := (isRobustlyConsistent_iff.mp hg'_rob) W' hW'_card hbdryW'
      have hy_comp : bdryProd H' W' (y ∘ reducedEdgeEmb (G n) Zhat B) =
          bdryProd H' W' (extendOne X' g') := by
        refine bdryProd_congr H' W' fun e' he' ↦ ?_
        have hnot := reducedEdgeEmb_notMem e'
        dsimp only [Function.comp_apply, y]
        rw [dite_eq_right_of_eq_false (eq_false hnot),
          extendOne_of_mem g (mem_projReducedEdges.mp (hbdryW' he')),
          extendOne_of_mem g' (hbdryW' he')]
        rfl
      have hsplit := bdryProd_reducedGraph H hcov h W' hyZ
      rw [hW'_map, hy_comp, hsat'] at hsplit
      rw [← hsplit]
      have hprod_lam' : ∏ v ∈ W', lam' v =
          (∏ v ∈ WB, lam v) * (bdryProd H WB (extendOne Zhat h))⁻¹ := by
        simp only [lam', reducedRhs, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        rw [← hW'_map, Finset.prod_map, ← prod_bdryProd_singleton, Finset.prod_map]
        rfl
      rw [hprod_lam', mul_assoc, inv_mul_cancel, mul_one]
    · -- Part 2: `Wout = W \ B` has `bdryEdges H Wout ⊆ Zhat`.
      have hbdry_out : bdryEdges H Wout ⊆ Zhat := by
        intro e he
        by_contra heZ
        obtain ⟨e', he'⟩ := exists_reducedEdgeEmb_of_notMem hcov heZ
        have hadj : (delGraph (G n) Zhat).Adj (H.tail e) (H.head e) :=
          delGraph_adj.mpr ⟨H.adj_tail_head e, by
            have heq : (⟨s(H.tail e, H.head e),
                (G n).mem_edgeSet.mpr (H.adj_tail_head e)⟩ : (G n).edgeSet) = e :=
              Subtype.ext (H.mk_eq e)
            rwa [heq]⟩
        obtain ⟨htB, hhB⟩ := hcov _ _ hadj
        rcases mem_bdryEdges.mp he with ⟨ht, _⟩ | ⟨_, hh⟩
        · exact (Finset.mem_sdiff.mp ht).2 htB
        · exact (Finset.mem_sdiff.mp hh).2 hhB
      have hcongr : bdryProd H Wout y = bdryProd H Wout (extendOne Zhat h) :=
        bdryProd_congr H Wout fun e he ↦ hyZ e (hbdry_out he)
      rw [hcongr]
      exact (isRobustlyConsistent_iff.mp hh_rob) Wout
        ((Finset.card_le_card Finset.sdiff_subset).trans hW) hbdry_out
  · -- `Ψ ⟨Z, f⟩ = 1`
    have h1 := hΨ_on_Zhat Z hZZhat f
    dsimp only at h1
    have hall : ∀ e : Z.1, f e = h ⟨e.1, hZZhat e.2⟩ := fun e ↦ (congrFun hh_res e).symm
    rw [h1]
    split_ifs with hc
    · rfl
    · exact absurd hall hc
  · -- `f' ≠ f → Ψ ⟨Z, f'⟩ = 0`
    intro f' hne
    have h1 := hΨ_on_Zhat Z hZZhat f'
    dsimp only at h1
    have hnot : ¬ ∀ e : Z.1, f' e = h ⟨e.1, hZZhat e.2⟩ := by
      intro hall
      apply hne
      ext e
      exact (hall e).trans (congrFun hh_res e)
    rw [h1]
    split_ifs with hc
    · exact absurd hc hnot
    · rfl

end Papers.arxiv_2407_09097
