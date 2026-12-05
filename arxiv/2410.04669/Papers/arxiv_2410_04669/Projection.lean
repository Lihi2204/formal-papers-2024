module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.ChromaticNSym

/-!
# Projection of $\mathbf{X}_D$ onto Chromatic Symmetric Functions (`arXiv:2410.04669v1`)

This module formalizes Section 3.2 ("Projection onto chromatic symmetric functions") of John M.
Campbell, *"A lift of chromatic symmetric functions to $\textsf{NSym}$"* (`arXiv:2410.04669v1`):

1. **Theorem 2 (`Papers.arxiv_2410_04669.forgetToSym_chromaticNSym`)**:
   For any finite loopless digraph $D$ (`hD : D.IsLoopless`, permitting antiparallel arcs $(u, v)$
   and $(v, u)$ per `main.tex:650`) with underlying undirected graph
   $G = D.\mathrm{toSimpleGraphInclusive}$ and any commutative ring $R$,
   $$\chi(\mathbf{X}_D) = X_G \in \Lambda_R.$$
2. **Self-loop sharpness (`Papers.arxiv_2410_04669.not_forgetToSym_chromaticNSym_top_fin_one`)**:
   Self-loops break Theorem 2: on `(⊤ : Digraph (Fin 1))`, $\mathbf{X}_D = 0$ while $X_G = p_{(1)}
   \ne 0$.

Concrete finite computations (Examples 6 and 7) are proved in `ProjectionExamples.lean`.

## Main declarations

- `Papers.arxiv_2410_04669.forgetToSym_chromaticNSym`
- `Papers.arxiv_2410_04669.not_forgetToSym_chromaticNSym_top_fin_one`

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Section 3.2:
  - Theorem 2 (`\label{theoremprojection}`, `main.tex:577-594`):
    `Papers.arxiv_2410_04669.forgetToSym_chromaticNSym`.
  - Loopless convention (`main.tex:650`) and sharpness:
    `Papers.arxiv_2410_04669.not_forgetToSym_chromaticNSym_top_fin_one`.

## Formalization Notes

None for the statements in this module (`Digraph.IsLoopless` reflects the paper's standing
looplessness convention at `main.tex:650`).
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset NSym TauCeti

section Projection

variable {V : Type*} [Fintype V]

/-- For a finite loopless digraph $D$, a subset $T \subseteq E(G)$ of the edges of the underlying
undirected graph $G = D.\mathrm{toSimpleGraphInclusive}$ induces an inclusion-exclusion identity on
the fiber $\{S \subseteq E(D) \mid \pi(S) = T\}$:
$$\sum_{\substack{S \subseteq E(D) \\ S.\mathrm{image}\,\pi = T}} (-1)^{|S|} = (-1)^{|T|}.$$
Indeed, for each undirected edge $e \in T$, its fiber $F_e \subseteq E(D)$ is nonempty (size $1$ or
$2$), so summing $(-1)^{|S_e|}$ over nonempty $S_e \subseteq F_e$ yields $-1$, and the product over
$e \in T$ gives $(-1)^{|T|}$. -/
private lemma sum_neg_one_pow_card_fiber_undirEdge {R : Type*} [CommRing R] (D : Digraph V)
    [DecidableEq V] [Fintype D.toSimpleGraphInclusive.edgeSet] (T : Finset (Sym2 V))
    (hT : T ⊆ D.toSimpleGraphInclusive.edgeFinset) :
    (∑ S ∈ (arcFinset D).powerset.filter (fun S ↦ S.image undirEdgeOfArc = T),
        (-1 : R) ^ S.card) = (-1 : R) ^ T.card := by
  classical
  let fiber : Sym2 V → Finset (V × V) := fun e ↦
    (arcFinset D).filter fun a ↦ undirEdgeOfArc a = e
  have hfiber : ∀ e ∈ T, (fiber e).Nonempty := by
    intro e he
    have heG := D.toSimpleGraphInclusive.mem_edgeFinset.mp (hT he)
    induction e using Sym2.ind with
    | _ u v =>
      rw [toSimpleGraphInclusive, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at heG
      rcases heG.2 with huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨mem_arcFinset_iff.mpr huv, undirEdgeOfArc_apply _⟩⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨mem_arcFinset_iff.mpr hvu, (undirEdgeOfArc_apply _).trans Sym2.eq_swap⟩⟩
  have hdisj : Set.PairwiseDisjoint (T : Set (Sym2 V)) fiber := by
    intro e₁ _ e₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hpow_sum : ∀ (s : Finset {e // e ∈ T}) (g : {e // e ∈ T} → ℕ),
      (-1 : R) ^ (∑ x ∈ s, g x) = ∏ x ∈ s, (-1 : R) ^ g x := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, pow_add, ih]
  have hbij :
      (∑ f ∈ T.pi (fun e ↦ (fiber e).powerset.erase ∅),
          ∏ e ∈ T.attach, (-1 : R) ^ (f e.1 e.2).card) =
        ∑ S ∈ (arcFinset D).powerset.filter (fun S ↦ S.image undirEdgeOfArc = T),
          (-1 : R) ^ S.card := by
    refine Finset.sum_bij (M := R) (s := T.pi (fun e ↦ (fiber e).powerset.erase ∅))
      (t := (arcFinset D).powerset.filter (fun S ↦ S.image undirEdgeOfArc = T))
      (fun f _ ↦ T.attach.biUnion fun e ↦ f e.1 e.2)
      ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_pi] at hf
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro a ha
        rw [Finset.mem_biUnion] at ha
        obtain ⟨e, _, hae⟩ := ha
        have hfe := Finset.mem_powerset.mp (Finset.mem_erase.mp (hf e.1 e.2)).2
        exact (Finset.mem_filter.mp (hfe hae)).1
      · ext e
        simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨a, ⟨e', he', hae'⟩, rfl⟩
          have hfe' := Finset.mem_powerset.mp (Finset.mem_erase.mp (hf e' he')).2
          rw [(Finset.mem_filter.mp (hfe' hae')).2]
          exact he'
        · intro he
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (hf e he)).1
          have hfe := Finset.mem_powerset.mp (Finset.mem_erase.mp (hf e he)).2
          exact ⟨a, ⟨e, he, ha⟩, (Finset.mem_filter.mp (hfe ha)).2⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [Finset.mem_pi] at hf₁ hf₂
      funext e he
      ext a
      have hmem : a ∈ T.attach.biUnion (fun e' ↦ f₁ e'.1 e'.2) ↔
          a ∈ T.attach.biUnion (fun e' ↦ f₂ e'.1 e'.2) := by rw [heq]
      constructor
      · intro ha
        have ha1 : a ∈ T.attach.biUnion (fun e' ↦ f₁ e'.1 e'.2) :=
          Finset.mem_biUnion.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, ha⟩
        obtain ⟨e', _, ha2⟩ := Finset.mem_biUnion.mp (hmem.mp ha1)
        have h1 := (Finset.mem_filter.mp
          ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hf₁ e he)).2) ha)).2
        have h2 := (Finset.mem_filter.mp
          ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hf₂ e'.1 e'.2)).2) ha2)).2
        have heeq : e = e'.1 := h1.symm.trans h2
        subst heeq
        exact ha2
      · intro ha
        have ha2 : a ∈ T.attach.biUnion (fun e' ↦ f₂ e'.1 e'.2) :=
          Finset.mem_biUnion.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, ha⟩
        obtain ⟨e', _, ha1⟩ := Finset.mem_biUnion.mp (hmem.mpr ha2)
        have h1 := (Finset.mem_filter.mp
          ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hf₁ e'.1 e'.2)).2) ha1)).2
        have h2 := (Finset.mem_filter.mp
          ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hf₂ e he)).2) ha)).2
        have heeq : e = e'.1 := h2.symm.trans h1
        subst heeq
        exact ha1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨fun e _ ↦ S.filter fun a ↦ undirEdgeOfArc a = e, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro e he
        rw [Finset.mem_erase, Finset.mem_powerset]
        refine ⟨?_, fun a ha ↦ ?_⟩
        · have heImg : e ∈ S.image undirEdgeOfArc := hS.2.symm ▸ he
          obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp heImg
          exact Finset.nonempty_iff_ne_empty.mp ⟨a, Finset.mem_filter.mpr ⟨haS, rfl⟩⟩
        · rw [Finset.mem_filter] at ha
          exact Finset.mem_filter.mpr ⟨hS.1 ha.1, ha.2⟩
      · ext a
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter]
        constructor
        · rintro ⟨e, _, haS, _⟩; exact haS
        · intro haS
          exact ⟨undirEdgeOfArc a, hS.2 ▸ Finset.mem_image_of_mem _ haS, haS, rfl⟩
    · intro f hf
      rw [Finset.mem_pi] at hf
      have hdisj_f : Set.PairwiseDisjoint (T.attach : Set {e // e ∈ T})
          (fun e ↦ f e.1 e.2) := by
        intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha₁ ha₂
        have hne' : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
        have h1 := Finset.mem_powerset.mp (Finset.mem_erase.mp (hf e₁.1 e₁.2)).2 ha₁
        have h2 := Finset.mem_powerset.mp (Finset.mem_erase.mp (hf e₂.1 e₂.2)).2 ha₂
        exact Finset.disjoint_left.mp (hdisj e₁.2 e₂.2 hne') h1 h2
      rw [Finset.card_biUnion hdisj_f, hpow_sum]
  have hprod_sum :
      (∑ f ∈ T.pi (fun e ↦ (fiber e).powerset.erase ∅),
          ∏ e ∈ T.attach, (-1 : R) ^ (f e.1 e.2).card) =
        ∏ e ∈ T, ∑ A ∈ (fiber e).powerset.erase ∅, (-1 : R) ^ A.card :=
    (Finset.prod_sum (s := T) (t := fun e ↦ (fiber e).powerset.erase ∅)
      (f := fun _ A ↦ (-1 : R) ^ A.card)).symm
  rw [← hbij, hprod_sum]
  have hterm : ∀ e ∈ T, (∑ A ∈ (fiber e).powerset.erase ∅, (-1 : R) ^ A.card) = -1 := by
    intro e he
    obtain ⟨a₀, ha₀⟩ := hfiber e he
    have hzero : (∑ A ∈ (fiber e).powerset, (-1 : R) ^ A.card) = 0 := by
      refine Finset.sum_involution (fun A _ ↦ if a₀ ∈ A then A.erase a₀ else insert a₀ A)
        ?_ ?_ ?_ ?_
      · intro A _
        split_ifs with haA
        · rw [← Finset.card_erase_add_one haA, pow_succ]
          ring
        · rw [Finset.card_insert_of_notMem haA, pow_succ]
          ring
      · intro A _ _ heq
        split_ifs at heq with haA
        · exact Finset.notMem_erase a₀ A (heq.symm ▸ haA)
        · exact haA (heq ▸ Finset.mem_insert_self a₀ A)
      · intro A hA
        rw [Finset.mem_powerset] at hA ⊢
        split_ifs with haA
        · exact (Finset.erase_subset _ _).trans hA
        · exact Finset.insert_subset_iff.mpr ⟨ha₀, hA⟩
      · intro A _
        by_cases haA : a₀ ∈ A
        · have hnm : a₀ ∉ A.erase a₀ := Finset.notMem_erase a₀ A
          rw [ite_eq_left haA, ite_eq_right hnm, Finset.insert_erase haA]
        · have him : a₀ ∈ insert a₀ A := Finset.mem_insert_self a₀ A
          rw [ite_eq_right haA, ite_eq_left him, Finset.erase_insert haA]
    rw [Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr (Finset.empty_subset _)), hzero,
      Finset.card_empty, pow_zero, zero_sub]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- **Theorem 2** (`\label{theoremprojection}`, `main.tex:577-579`):
for every finite loopless digraph $D$ (`hD : D.IsLoopless`, permitting bidirectional arcs $(u, v)$
and $(v, u)$) with underlying undirected simple graph $G = D.\mathrm{toSimpleGraphInclusive}$ and
any commutative ring $R$, the forgetful algebra homomorphism $\chi : \mathrm{NSym}(R) \to \Lambda_R$
maps $\mathbf{X}_D$ to Stanley's chromatic symmetric function $X_G$:
$$\chi(\mathbf{X}_D) = X_G.$$ -/
theorem forgetToSym_chromaticNSym (R : Type*) [CommRing R] (D : Digraph V) (hD : D.IsLoopless) :
    NSym.forgetToSym R (chromaticNSym R D) =
      SimpleGraph.chromaticSymm R D.toSimpleGraphInclusive := by
  classical
  let G := D.toSimpleGraphInclusive
  rw [chromaticNSym_def, map_sum, SimpleGraph.chromaticSymm_eq_sum_psumPart]
  have hmap_term : ∀ S ∈ (arcFinset D).powerset,
      NSym.forgetToSym R (((-1 : R) ^ S.card) • PsiBasis (alpha D S)) =
        ((-1 : R) ^ S.card) • DirectSum.of _ (Fintype.card V)
          (stablePsumPartBases R (SimpleGraph.componentPartition (spanningSimpleGraph S))) := by
    intro S _
    rw [map_smul, NSym.forgetToSym_PsiBasis]
    have h1 : (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (compWeight (alpha D S))
          (stablePsumPartBases R (partitionOfComp (alpha D S))) : SymmetricFunction R) =
        DirectSum.of _ (Fintype.card V)
          (stablePsumPartBases R (SimpleGraph.componentPartition (spanningSimpleGraph S))) := by
      refine SymmetricFunction.ext_specialization fun d ↦ ?_
      rw [SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stablePsumPart_bases, coe_stableSymmetricProj_stablePsumPart_bases,
        MvPolynomial.psumPart, MvPolynomial.psumPart, partitionOfComp_alpha D S]
    rw [h1]
  rw [Finset.sum_congr rfl hmap_term]
  have himg_sub : ∀ S ∈ (arcFinset D).powerset, S.image undirEdgeOfArc ⊆ G.edgeFinset := by
    intro S hS e he
    obtain ⟨⟨u, v⟩, huvS, rfl⟩ := Finset.mem_image.mp he
    have huvD : D.Adj u v := mem_arcFinset_iff.mp (Finset.mem_powerset.mp hS huvS)
    have hne : u ≠ v := hD.ne_of_adj huvD
    rw [undirEdgeOfArc_apply]
    exact G.mem_edgeFinset.mpr ⟨hne, Or.inl huvD⟩
  have hfib : (∑ T ∈ G.edgeFinset.powerset,
        ∑ S ∈ (arcFinset D).powerset with S.image undirEdgeOfArc = T,
          ((-1 : R) ^ S.card) •
            (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (Fintype.card V)
              (stablePsumPartBases R (SimpleGraph.componentPartition (spanningSimpleGraph S))) :
              SymmetricFunction R)) =
      ∑ S ∈ (arcFinset D).powerset, ((-1 : R) ^ S.card) •
        (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (Fintype.card V)
          (stablePsumPartBases R (SimpleGraph.componentPartition (spanningSimpleGraph S))) :
          SymmetricFunction R) :=
    Finset.sum_fiberwise_of_maps_to
      (fun S hS ↦ Finset.mem_powerset.mpr (himg_sub S hS)) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hT_sub : T ⊆ G.edgeFinset := Finset.mem_powerset.mp hT
  have hcongr_inner : (∑ S ∈ (arcFinset D).powerset.filter (fun S ↦ S.image undirEdgeOfArc = T),
        ((-1 : R) ^ S.card) • DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m))
          (Fintype.card V)
          (stablePsumPartBases R (SimpleGraph.componentPartition (spanningSimpleGraph S)))) =
      (∑ S ∈ (arcFinset D).powerset.filter (fun S ↦ S.image undirEdgeOfArc = T),
          (-1 : R) ^ S.card) •
        DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (Fintype.card V)
          (stablePsumPartBases R (SimpleGraph.componentPartition
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))))) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hST : S.image undirEdgeOfArc = T := (Finset.mem_filter.mp hS).2
    rw [spanningSimpleGraph_eq_fromEdgeSet_image, hST]
  rw [hcongr_inner, sum_neg_one_pow_card_fiber_undirEdge D T hT_sub]

/-- Looplessness sharpness for Theorem 2: on the 1-vertex complete digraph `(⊤ : Digraph (Fin 1))`
(which has a self-loop `(0, 0)`), `chromaticNSym R ⊤ = 0`, whereas
`SimpleGraph.chromaticSymm R (⊤ : Digraph (Fin 1)).toSimpleGraphInclusive = p_{(1)} ≠ 0`. -/
theorem not_forgetToSym_chromaticNSym_top_fin_one (R : Type*) [CommRing R] [Nontrivial R] :
    NSym.forgetToSym R (chromaticNSym R (⊤ : Digraph (Fin 1))) ≠
      SimpleGraph.chromaticSymm R (⊤ : Digraph (Fin 1)).toSimpleGraphInclusive := by
  classical
  have harc : arcFinset (⊤ : Digraph (Fin 1)) = {(0, 0)} := by
    ext ⟨u, v⟩
    simp [Fin.eq_zero u, Fin.eq_zero v]
  have halpha : ∀ S : Finset (Fin 1 × Fin 1),
      alpha (⊤ : Digraph (Fin 1)) S = [(1 : ℕ+)] := by
    intro S
    have hconn : (spanningSimpleGraph S).Connected :=
      ⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩
    have hpart := (SimpleGraph.componentPartition_eq_indiscrete_iff
      (spanningSimpleGraph S)).mpr hconn
    have h1 : (partitionOfComp (alpha (⊤ : Digraph (Fin 1)) S)).parts = {(1 : ℕ)} := by
      rw [partitionOfComp_alpha (⊤ : Digraph (Fin 1)) S, hpart, Fintype.card_fin,
        Nat.Partition.indiscrete_parts (by decide)]
    exact partitionOfComp_parts_eq_singleton_iff.mp h1
  have hX : chromaticNSym R (⊤ : Digraph (Fin 1)) = 0 := by
    rw [chromaticNSym_def, harc]
    have hpow : ({(0, 0)} : Finset (Fin 1 × Fin 1)).powerset = {∅, {(0, 0)}} := by decide
    rw [hpow, Finset.sum_pair (by decide), halpha ∅, halpha {(0, 0)}]
    simp
  have hG : (⊤ : Digraph (Fin 1)).toSimpleGraphInclusive = ⊥ := by
    ext u v
    simp [Fin.eq_zero u, Fin.eq_zero v]
  intro heq
  have hspec := congrArg (SymmetricFunction.specialization R 1) heq
  have hedge_bot : ∀ (inst : Fintype (⊥ : SimpleGraph (Fin 1)).edgeSet),
      @SimpleGraph.edgeFinset (Fin 1) ⊥ inst = ∅ := by
    intro inst
    ext e
    simp
  rw [hX, map_zero, map_zero, hG, SimpleGraph.chromaticSymm_eq_sum_psumPart, hedge_bot _] at hspec
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
    SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stablePsumPart_bases, MvPolynomial.psumPart] at hspec
  have hfe : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 1))) : Set (Sym2 (Fin 1))) = ⊥ := by
    ext u v
    simp
  have hbot_conn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩
  rw [hfe,
    (SimpleGraph.componentPartition_eq_indiscrete_iff (⊥ : SimpleGraph (Fin 1))).mpr hbot_conn,
    Nat.Partition.indiscrete_parts (by decide), Fintype.card_fin, Multiset.map_singleton,
    Multiset.prod_singleton, MvPolynomial.psum_one, Fin.sum_univ_one] at hspec
  exact MvPolynomial.X_ne_zero (0 : Fin 1) hspec.symm

end Projection

end Papers.arxiv_2410_04669
