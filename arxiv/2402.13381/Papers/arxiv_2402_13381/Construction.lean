module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.GIRS

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Topological TSS Construction, Universality Theorem, and GIRS Equivalence

This module formalizes the topological construction algorithm converting an arbitrary
graph-partitioned matrix over a finite tree into a minimal tree semi-separable (TSS) generator,
together with the universality and rank-profile minimality theorem, the converse equivalence
between the graph-induced rank structure (GIRS) property and bounded TSS rank profiles, rooted
spinner compression identities, and concrete non-degenerate rational witnesses on
`SimpleGraph.pathGraph 3` (`arXiv:2402.13381v2`), under standard Lean axioms.

## Main declarations

- **Unit Hankel generator factors**: `TSSGenerator.unitHankelLeft`,
  `TSSGenerator.unitHankelRight`, `TSSGenerator.unitHankelBlock_toMatrix_eq_mul`,
  `TSSGenerator.unitHankelRight_fst`, `TSSGenerator.unitHankelLeft_snd`,
  `TSSGenerator.trans_mul_unitHankelRight`, `TSSGenerator.unitHankelLeft_mul_trans`.
- **Topological TSS construction & rooted spinner identities**:
  `exists_tssGenerator_unitHankelBlock`, `constructTSSGenerator`,
  `constructTSSGenerator_toMatrix`, `constructTSSGenerator_rankProfile`,
  `constructTSSGenerator_diag`, `constructTSSGenerator_trans_symm`,
  `constructTSSGenerator_unitHankelLeft_mul_unitHankelRight`,
  `constructTSSGenerator_mulVec_unitHankelLeft_injective`,
  `constructTSSGenerator_mulVec_unitHankelRight_surjective`,
  `constructTSSGenerator_spinnerB`, `constructTSSGenerator_spinnerP`,
  `constructTSSGenerator_spinnerC`, `constructTSSGenerator_spinnerQ`,
  `constructTSSGenerator_spinnerU_mul_unitHankelRight`,
  `constructTSSGenerator_unitHankelLeft_mul_spinnerU`,
  `constructTSSGenerator_spinnerV_self`,
  `constructTSSGenerator_spinnerV_mul_unitHankelRight`,
  `constructTSSGenerator_unitHankelLeft_mul_spinnerV`,
  `constructTSSGenerator_spinnerW_mul_unitHankelRight`,
  `constructTSSGenerator_unitHankelLeft_mul_spinnerW`.
- **Universality, minimality, and GIRS equivalence**:
  `exists_isTSSWithRankProfile_unitHankelBlock`,
  `isTSSWithRankProfile_iff_forall_rank_le`,
  `exists_minimal_isTSSWithRankProfile`,
  `hasGIRS_iff_forall_unitHankelBlock_rank_le`,
  `hasGIRS_iff_exists_isTSSWithRankProfile`.
- **Concrete non-degenerate rational witnesses**:
  `pathGraphThreeDenseWitness`, `unitHankelBlock_rank_pathGraphThreeDenseWitness`,
  `constructTSSGenerator_pathGraphThreeDenseWitness_spec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v2`):
`\label{sec:universality}`, the GIRS converse corollary (`main.tex`
lines 585–587), and `\label{sec:proofuniversality}`.

## Formalization Notes

None. (Minor typographic slips in `\label{alg:construction}` of `main.tex` are normalized directly:
in step 2(a) the child count in $\mathbf{G}_{(i,j)}$ is $\alpha$ rather than $\beta$, in step 2(c)
$\mathbf{B}^i_j = \mathbf{Z}_{(i,j)}^i$ rather than $\mathbf{Z}_{(i,j)}^1$, and in steps 3(a)–(c)
the sibling darts enter parent $j$ as $(v_t, j)$ with column blocks indexed by
$\overline{\mathcal{D}}(j)$, $\mathcal{D}(v_t)$, and $j$, giving $\mathbf{P}^j_i =
\mathbf{Z}_{(j,i)}^j$ and $\mathbf{W}^j_{i,k} = \mathbf{Z}_{(j,i)}^{\overline{\mathcal{D}}(j)}$.
The GIRS converse corollary at `main.tex:585-587` is proved for arbitrary $c \in \mathbb{R}$,
strictly generalizing $c > 0$.)
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

/-! ## Section 1. Unit Hankel Generator Factors and Path Identities -/

private lemma isChild_asymm {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {r a b : V}
    (hab : hG.IsChild r a b) (hba : hG.IsChild r b a) : False := by
  have h₁ := (hG.isChild_iff_adj_and_dist_eq.mp hab).2
  have h₂ := (hG.isChild_iff_adj_and_dist_eq.mp hba).2
  omega

section UnitHankelTreeHelpers

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma unitHankelFinset_subset_of_incoming (hG : G.IsTree) {d d' : G.Dart}
    (hd : d'.snd = d.fst) (hne : d' ≠ d.symm) :
    unitHankelFinset G d' ⊆ unitHankelFinset G d := by
  intro v hv
  have hv_set : v ∈ (unitHankelFinset G d : Set V) := by
    rw [coe_unitHankelFinset_eq_insert_iUnion hG d]
    exact Set.mem_insert_of_mem d.fst
      (Set.mem_iUnion.mpr ⟨⟨d', ⟨hd, hne⟩⟩, Finset.mem_coe.mpr hv⟩)
  exact Finset.mem_coe.mp hv_set

private lemma card_unitHankelFinset_lt_of_incoming (hG : G.IsTree) {d d' : G.Dart}
    (hd : d'.snd = d.fst) (hne : d' ≠ d.symm) :
    (unitHankelFinset G d').card < (unitHankelFinset G d).card := by
  refine Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (unitHankelFinset_subset_of_incoming hG hd hne)).mpr ?_)
  exact ⟨d.fst, fst_mem_unitHankelFinset G d, hd ▸ snd_notMem_unitHankelFinset hG d'⟩

private lemma notMem_unitHankelFinset_of_cons_isPath (hG : G.IsTree) {u w i : V}
    (hadj : G.Adj u w) {q : G.Walk w i} (hp : (SimpleGraph.Walk.cons hadj q).IsPath) :
    i ∉ unitHankelFinset G ⟨(u, w), hadj⟩ := by
  have hu_not : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
  have he_not : s(w, u) ∉ q.edges := fun he ↦
    hu_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges q he)
  have hi_wu : i ∈ G.bridgeReachSet w u :=
    SimpleGraph.Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges
      (G.self_mem_bridgeReachSet w u) he_not q.end_mem_support
  rw [mem_unitHankelFinset_iff]
  exact Set.disjoint_right.mp (hG.isBridge_of_adj hadj).disjoint_bridgeReachSet hi_wu

private lemma uniquePath_eq_append_cons_of_unitHankelFinset (hG : G.IsTree) (d : G.Dart)
    {j i : V} (hj : j ∈ unitHankelFinset G d) (hi : i ∉ unitHankelFinset G d) :
    hG.uniquePath j i =
      (hG.uniquePath j d.fst).append (.cons d.adj (hG.uniquePath d.snd i)) := by
  have hj_br : j ∈ G.bridgeReachSet d.fst d.snd := mem_unitHankelFinset_iff.mp hj
  have hi_br : i ∈ G.bridgeReachSet d.snd d.fst :=
    (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
      (hG.isBridge_of_adj d.adj) i).mpr (mem_unitHankelFinset_iff.not.mp hi)
  let p₁ := hG.uniquePath j d.fst; let p₂ := hG.uniquePath d.snd i
  have hp₁_mem : ∀ u ∈ p₁.support, u ∈ G.bridgeReachSet d.fst d.snd := fun u hu ↦
    (hG.isBridge_of_adj d.adj).mem_bridgeReachSet_of_mem_support_of_isPath
      (hG.uniquePath_isPath j d.fst) hj_br (G.self_mem_bridgeReachSet d.fst d.snd) hu
  have hp₂_mem : ∀ v ∈ p₂.support, v ∈ G.bridgeReachSet d.snd d.fst := fun v hv ↦
    (hG.isBridge_of_adj d.adj.symm).mem_bridgeReachSet_of_mem_support_of_isPath
      (hG.uniquePath_isPath d.snd i) (G.self_mem_bridgeReachSet d.snd d.fst) hi_br hv
  have hpath : (p₁.append (.cons d.adj p₂)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨(hG.uniquePath_isPath j d.fst).support_nodup,
      (hG.uniquePath_isPath d.snd i).support_nodup, fun u hu v hv huv ↦ ?_⟩
    subst huv
    exact Set.disjoint_left.mp (hG.isBridge_of_adj d.adj).disjoint_bridgeReachSet
      (hp₁_mem u hu) (hp₂_mem u hv)
  exact (hG.uniquePath_eq_of_isPath hpath).symm

end UnitHankelTreeHelpers

section UnitHankelRight

variable {V R : Type*} [Fintype V] [Semiring R] {G : SimpleGraph V}
  {m n : V → Type*} {σ : G.Dart → Type*} [∀ d, Fintype (σ d)]

/-- Input factor $\mathbf{Y}_d$ induced by a TSS generator `S` on dart `d`, collecting inputs inside
`unitHankelFinset G d` along unique tree paths to `d.fst` into the state on `d`. -/
noncomputable def TSSGenerator.unitHankelRight (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) : Matrix (σ d) (Σ j : unitHankelFinset G d, n j.1) R :=
  of fun a q ↦ S.walkInput (hG.uniquePath q.1.1 d.fst) d rfl a q.2
theorem TSSGenerator.unitHankelRight_def (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) : S.unitHankelRight hG d =
      of fun a q ↦ S.walkInput (hG.uniquePath q.1.1 d.fst) d rfl a q.2 := rfl
@[simp, grind =] theorem TSSGenerator.unitHankelRight_apply (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (d : G.Dart) (a : σ d) (q : Σ j : unitHankelFinset G d, n j.1) :
    S.unitHankelRight hG d a q = S.walkInput (hG.uniquePath q.1.1 d.fst) d rfl a q.2 := rfl

/-- Restricting `S.unitHankelRight hG d` to the column block at `d.fst` recovers `S.inp d`. -/
theorem TSSGenerator.unitHankelRight_fst (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) :
    (of fun a c ↦ S.unitHankelRight hG d a ⟨⟨d.fst, fst_mem_unitHankelFinset G d⟩, c⟩) =
      S.inp d := by ext a c; simp

/-- For an incoming dart `d_in` at `d_out.fst` distinct from `d_out.symm`, `unitHankelFinset G d_in`
is contained in `unitHankelFinset G d_out` and left-multiplying `S.unitHankelRight hG d_in` by
`S.trans d_out d_in hd` yields the corresponding submatrix of `S.unitHankelRight hG d_out`. -/
theorem TSSGenerator.trans_mul_unitHankelRight (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    {d_out d_in : G.Dart} (hd : d_in.snd = d_out.fst) (hne : d_in ≠ d_out.symm) :
    ∃ hsub : unitHankelFinset G d_in ⊆ unitHankelFinset G d_out,
      S.trans d_out d_in hd * S.unitHankelRight hG d_in =
        (S.unitHankelRight hG d_out).submatrix id (fun q ↦ ⟨⟨q.1.1, hsub q.1.2⟩, q.2⟩) := by
  refine ⟨unitHankelFinset_subset_of_incoming hG hd hne, ?_⟩
  ext a ⟨⟨j, hj⟩, c⟩
  have hpath := uniquePath_eq_append_cons_of_unitHankelFinset hG d_in hj
    (snd_notMem_unitHankelFinset hG d_in)
  rw [hG.uniquePath_self] at hpath
  rcases d_in with ⟨⟨u, v⟩, hadj⟩; dsimp only at hd hpath ⊢; subst hd
  rw [submatrix_apply, id_eq, unitHankelRight_apply, hpath, S.walkInput_append_cons,
    S.dartPropagator_nil, Matrix.mul_apply, Matrix.mul_apply]; rfl

end UnitHankelRight

section UnitHankelLeft

variable {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R] {G : SimpleGraph V}
  {m n : V → Type*} {σ : G.Dart → Type*} [∀ d, Fintype (σ d)]

/-- Output factor $\mathbf{X}_d$ induced by a TSS generator `S` on dart `d`, propagating the state
on `d` along unique tree paths from `d.snd` to vertices outside `unitHankelFinset G d`. -/
noncomputable def TSSGenerator.unitHankelLeft (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) : Matrix (Σ i : ((unitHankelFinset G d)ᶜ : Finset V), m i.1) (σ d) R :=
  of fun p b ↦ S.walkTransfer d rfl (hG.uniquePath d.snd p.1.1) p.2 b
theorem TSSGenerator.unitHankelLeft_def (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) : S.unitHankelLeft hG d =
      of fun p b ↦ S.walkTransfer d rfl (hG.uniquePath d.snd p.1.1) p.2 b := rfl
@[simp, grind =] theorem TSSGenerator.unitHankelLeft_apply (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (d : G.Dart) (p : Σ i : ((unitHankelFinset G d)ᶜ : Finset V), m i.1)
    (b : σ d) :
    S.unitHankelLeft hG d p b = S.walkTransfer d rfl (hG.uniquePath d.snd p.1.1) p.2 b := rfl

/-- Every unit Hankel block of `S.toMatrix hG` factors through the dart state space `σ d` as
`S.unitHankelLeft hG d * S.unitHankelRight hG d`. -/
theorem TSSGenerator.unitHankelBlock_toMatrix_eq_mul (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) :
    unitHankelBlock G (S.toMatrix hG) d = S.unitHankelLeft hG d * S.unitHankelRight hG d := by
  rcases d with ⟨⟨u, v⟩, hadj⟩; ext ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, c⟩
  rw [unitHankelBlock_apply, toMatrix_apply,
    uniquePath_eq_append_cons_of_unitHankelFinset hG ⟨(u, v), hadj⟩ hj (Finset.mem_compl.mp hi),
    S.evalWalk_append_cons, Matrix.mul_apply, Matrix.mul_apply]; rfl

/-- Restricting `S.unitHankelLeft hG d` to the row block at `d.snd` recovers `S.out d`. -/
theorem TSSGenerator.unitHankelLeft_snd (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (d : G.Dart) :
    (of fun x b ↦
      S.unitHankelLeft hG d ⟨⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩, x⟩
        b) = S.out d := by ext x b; simp

/-- For an incoming dart `d_in` at `d_out.fst` distinct from `d_out.symm`,
`(unitHankelFinset G d_out)ᶜ` is contained in `(unitHankelFinset G d_in)ᶜ` and right-multiplying
`S.unitHankelLeft hG d_out` by `S.trans d_out d_in hd` yields the corresponding submatrix of
`S.unitHankelLeft hG d_in`. -/
theorem TSSGenerator.unitHankelLeft_mul_trans (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    {d_out d_in : G.Dart} (hd : d_in.snd = d_out.fst) (hne : d_in ≠ d_out.symm) :
    ∃ hsub : (unitHankelFinset G d_out)ᶜ ⊆ (unitHankelFinset G d_in)ᶜ,
      S.unitHankelLeft hG d_out * S.trans d_out d_in hd =
        (S.unitHankelLeft hG d_in).submatrix (fun p ↦ ⟨⟨p.1.1, hsub p.1.2⟩, p.2⟩) id := by
  refine ⟨Finset.compl_subset_compl.mpr (unitHankelFinset_subset_of_incoming hG hd hne), ?_⟩
  ext ⟨⟨i, hi⟩, x⟩ b
  have hpath := uniquePath_eq_append_cons_of_unitHankelFinset hG d_out
    (fst_mem_unitHankelFinset G d_out) (Finset.mem_compl.mp hi)
  rw [hG.uniquePath_self, SimpleGraph.Walk.nil_append] at hpath
  rcases d_out with ⟨⟨u, w⟩, hadj⟩; dsimp only at hd hpath ⊢; subst hd
  rw [submatrix_apply, id_eq, unitHankelLeft_apply, hpath, S.walkTransfer_cons,
    Matrix.mul_apply, Matrix.mul_apply]; rfl

end UnitHankelLeft

/-! ## Section 2. Unified Topological Construction Algorithm and Spinner Identities -/

section IncomingPartition

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : V → Type*}

private noncomputable def incomingDartFinset (G : SimpleGraph V) (d : G.Dart) : Finset G.Dart :=
  {d' : G.Dart | d'.snd = d.fst ∧ d' ≠ d.symm}.toFinite.toFinset

private lemma mem_incomingDartFinset {d d' : G.Dart} :
    d' ∈ incomingDartFinset G d ↔ d'.snd = d.fst ∧ d' ≠ d.symm :=
  Set.Finite.mem_toFinset _

private def partColToCol (hG : G.IsTree) (d : G.Dart) :
    (n d.fst) ⊕ (Σ d' : incomingDartFinset G d, Σ j : unitHankelFinset G d'.1, n j.1) →
      (Σ j : unitHankelFinset G d, n j.1)
  | Sum.inl c => ⟨⟨d.fst, fst_mem_unitHankelFinset G d⟩, c⟩
  | Sum.inr ⟨d', ⟨j, c⟩⟩ =>
    ⟨⟨j.1, unitHankelFinset_subset_of_incoming hG (mem_incomingDartFinset.mp d'.2).1
      (mem_incomingDartFinset.mp d'.2).2 j.2⟩, c⟩

private lemma partColToCol_injective (hG : G.IsTree) (d : G.Dart) :
    Function.Injective (partColToCol (n := n) hG d) := by
  intro u₁ u₂ heq
  rcases u₁ with c₁ | ⟨d₁, ⟨j₁, c₁⟩⟩ <;> rcases u₂ with c₂ | ⟨d₂, ⟨j₂, c₂⟩⟩
  · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  · exfalso
    have hfst : d.fst = j₂.1 := congrArg (fun q ↦ q.1.1) heq
    have hsnd : d₂.1.snd = d.fst := (mem_incomingDartFinset.mp d₂.2).1
    exact snd_notMem_unitHankelFinset hG d₂.1 (hsnd.trans hfst ▸ j₂.2)
  · exfalso
    have hfst : j₁.1 = d.fst := congrArg (fun q ↦ q.1.1) heq
    have hsnd : d₁.1.snd = d.fst := (mem_incomingDartFinset.mp d₁.2).1
    exact snd_notMem_unitHankelFinset hG d₁.1 (hsnd.trans hfst.symm ▸ j₁.2)
  · have hj_val : j₁.1 = j₂.1 := congrArg (fun q ↦ q.1.1) heq
    have hd_eq : d₁ = d₂ := by
      by_contra hne
      let s₁ : {x : G.Dart // x.snd = d.fst ∧ x ≠ d.symm} :=
        ⟨d₁.1, mem_incomingDartFinset.mp d₁.2⟩
      let s₂ : {x : G.Dart // x.snd = d.fst ∧ x ≠ d.symm} :=
        ⟨d₂.1, mem_incomingDartFinset.mp d₂.2⟩
      have hs_ne : s₁ ≠ s₂ := fun hs ↦
        hne (Subtype.ext (congrArg (fun x : {x : G.Dart // x.snd = d.fst ∧ x ≠ d.symm} ↦ x.1) hs))
      have hdisj := pairwise_disjoint_unitHankelFinset hG d hs_ne
      exact Finset.disjoint_left.mp hdisj j₁.2 (hj_val ▸ j₂.2)
    subst hd_eq
    have hj_eq : j₁ = j₂ := Subtype.ext hj_val; subst hj_eq
    have hc_eq : c₁ = c₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; subst hc_eq
    rfl

private noncomputable def partColInv [DecidableEq V] (hG : G.IsTree) (d : G.Dart) :
    (Σ j : unitHankelFinset G d, n j.1) →
      (n d.fst) ⊕ (Σ d' : incomingDartFinset G d, Σ j : unitHankelFinset G d'.1, n j.1) :=
  fun ⟨⟨v, hv⟩, c⟩ ↦
    if hvf : v = d.fst then
      Sum.inl (hvf ▸ c)
    else
      have hex : ∃ x : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
          v ∈ unitHankelFinset G x.1 := by
        have hv_set : v ∈ (unitHankelFinset G d : Set V) := hv
        rw [coe_unitHankelFinset_eq_insert_iUnion hG d] at hv_set
        simpa [Set.mem_insert_iff, hvf, Set.mem_iUnion] using hv_set
      Sum.inr ⟨⟨hex.choose.1, mem_incomingDartFinset.mpr hex.choose.2⟩,
        ⟨⟨v, hex.choose_spec⟩, c⟩⟩

private lemma partColToCol_partColInv [DecidableEq V] (hG : G.IsTree) (d : G.Dart)
    (q : Σ j : unitHankelFinset G d, n j.1) :
    partColToCol hG d (partColInv hG d q) = q := by
  rcases q with ⟨⟨v, hv⟩, c⟩
  dsimp only [partColInv]
  split_ifs with hvf
  · subst hvf
    rfl
  · rfl

private noncomputable def partColEquiv [DecidableEq V] (hG : G.IsTree) (d : G.Dart) :
    ((n d.fst) ⊕ (Σ d' : incomingDartFinset G d, Σ j : unitHankelFinset G d'.1, n j.1)) ≃
      (Σ j : unitHankelFinset G d, n j.1) where
  toFun := partColToCol hG d
  invFun := partColInv hG d
  left_inv u := partColToCol_injective hG d (partColToCol_partColInv hG d (partColToCol hG d u))
  right_inv := partColToCol_partColInv hG d

end IncomingPartition

section TopologicalConstruction

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
  {G : SimpleGraph V} {m n : V → Type*} [∀ j, Fintype (n j)]

private lemma rank_mul_eq_of_mulVec_surjective {α β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix α β F) (N : Matrix β γ F) (hN : Function.Surjective N.mulVec) :
    (M * N).rank = M.rank := by
  have hrange : LinearMap.range (M * N).mulVecLin = LinearMap.range M.mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hN, Submodule.map_top]
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma rank_mul_le_right_of_field {α β γ : Type*} [Fintype β] [Fintype γ]
    (X : Matrix α β F) (Z : Matrix β γ F) : (X * Z).rank ≤ Z.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le X.mulVecLin (LinearMap.range Z.mulVecLin)

private lemma mulVec_surjective_of_rank_eq {α γ : Type*} {k : ℕ} [Fintype γ]
    (X : Matrix α (Fin k) F) (Z : Matrix (Fin k) γ F) (hXZ : (X * Z).rank = k) :
    Function.Surjective Z.mulVec := by
  have hk_le : k ≤ Z.rank := hXZ.symm.le.trans (rank_mul_le_right_of_field X Z)
  have hz_le : Z.rank ≤ k := by simpa using Z.rank_le_card_height
  have hz_eq : Module.finrank F (LinearMap.range Z.mulVecLin) = Module.finrank F (Fin k → F) := by
    rw [← Matrix.rank, Module.finrank_fin_fun]; omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hz_eq)

private abbrev StepMid (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) : Type _ :=
  (n d.fst) ⊕ (Σ d' : incomingDartFinset G d, Fin (unitHankelBlock G T d'.1).rank)

private abbrev StepPack (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) : Type _ :=
  { q : Matrix (Σ i : ((unitHankelFinset G d)ᶜ : Finset V), m i.1)
          (Fin (unitHankelBlock G T d).rank) F ×
        Matrix (Fin (unitHankelBlock G T d).rank) (StepMid T d) F ×
        Matrix (Fin (unitHankelBlock G T d).rank) (Σ j : unitHankelFinset G d, n j.1) F //
    q.1 * q.2.2 = unitHankelBlock G T d ∧ Function.Surjective q.2.2.mulVec }

private def buildF (hG : G.IsTree) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart)
    (prevX : ∀ d' : incomingDartFinset G d,
      Matrix (Σ i : ((unitHankelFinset G d'.1)ᶜ : Finset V), m i.1)
        (Fin (unitHankelBlock G T d'.1).rank) F) :
    Matrix (Σ i : ((unitHankelFinset G d)ᶜ : Finset V), m i.1) (StepMid T d) F :=
  of fun p u ↦ match u with
    | Sum.inl c => T ⟨p.1.1, p.2⟩ ⟨d.fst, c⟩
    | Sum.inr ⟨d', k⟩ => prevX d' ⟨⟨p.1.1, Finset.mem_compl.mpr fun hmem ↦ Finset.mem_compl.mp p.1.2
        (unitHankelFinset_subset_of_incoming hG (mem_incomingDartFinset.mp d'.2).1
          (mem_incomingDartFinset.mp d'.2).2 hmem)⟩, p.2⟩ k

private noncomputable def buildGRaw (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart)
    (prevY : ∀ d' : incomingDartFinset G d,
      Matrix (Fin (unitHankelBlock G T d'.1).rank) (Σ j : unitHankelFinset G d'.1, n j.1) F) :
    Matrix (StepMid T d)
      ((n d.fst) ⊕ (Σ d' : incomingDartFinset G d, Σ j : unitHankelFinset G d'.1, n j.1)) F := by
  classical
  exact of fun u v ↦ match u, v with
    | Sum.inl c₁, Sum.inl c₂ => if c₁ = c₂ then 1 else 0
    | Sum.inr ⟨d₁, k⟩, Sum.inr ⟨d₂, q⟩ =>
      if h : d₁ = d₂ then prevY d₂ (finCongr (by rw [h]) k) q else 0
    | _, _ => 0

private noncomputable def buildG (hG : G.IsTree) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F)
    (d : G.Dart) (prevY : ∀ d' : incomingDartFinset G d,
      Matrix (Fin (unitHankelBlock G T d'.1).rank) (Σ j : unitHankelFinset G d'.1, n j.1) F) :
    Matrix (StepMid T d) (Σ j : unitHankelFinset G d, n j.1) F :=
  (buildGRaw T d prevY).submatrix id (partColEquiv hG d).symm

private lemma buildF_mul_buildG (hG : G.IsTree) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F)
    (d : G.Dart) (prevX : ∀ d' : incomingDartFinset G d,
      Matrix (Σ i : ((unitHankelFinset G d'.1)ᶜ : Finset V), m i.1)
        (Fin (unitHankelBlock G T d'.1).rank) F)
    (prevY : ∀ d' : incomingDartFinset G d,
      Matrix (Fin (unitHankelBlock G T d'.1).rank) (Σ j : unitHankelFinset G d'.1, n j.1) F)
    (hXY : ∀ d' : incomingDartFinset G d, prevX d' * prevY d' = unitHankelBlock G T d'.1) :
    buildF hG T d prevX * buildG hG T d prevY = unitHankelBlock G T d := by
  classical
  have hsub : buildF hG T d prevX * buildG hG T d prevY =
      (buildF hG T d prevX * buildGRaw T d prevY).submatrix id (partColEquiv hG d).symm := by
    simpa [buildG] using submatrix_mul_equiv (buildF hG T d prevX) (buildGRaw T d prevY)
      id (Equiv.refl (StepMid T d)) (partColEquiv hG d).symm
  rw [hsub]
  ext p q
  rw [submatrix_apply, id_eq]
  obtain ⟨u, rfl⟩ := (partColEquiv hG d).surjective q
  rw [Equiv.symm_apply_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases u with c | ⟨d', ⟨j, c⟩⟩
  · simp [buildF, buildGRaw, partColEquiv, partColToCol]
  · simp only [buildF, buildGRaw, of_apply, mul_zero, Finset.sum_const_zero, zero_add,
      Fintype.sum_sigma]
    rw [Fintype.sum_eq_single d' fun d₁ hd₁ ↦
      Finset.sum_eq_zero fun k _ ↦ by simp [hd₁]]
    simp only [↓reduceDIte, finCongr_refl, Equiv.refl_apply]
    have hi' : p.1.1 ∈ (unitHankelFinset G d'.1)ᶜ :=
      Finset.mem_compl.mpr fun hmem ↦ Finset.mem_compl.mp p.1.2
        (unitHankelFinset_subset_of_incoming hG (mem_incomingDartFinset.mp d'.2).1
          (mem_incomingDartFinset.mp d'.2).2 hmem)
    have hprod := congrFun (congrFun (hXY d') ⟨⟨p.1.1, hi'⟩, p.2⟩) ⟨j, c⟩
    rw [Matrix.mul_apply, unitHankelBlock_apply] at hprod
    exact hprod

private lemma mulVec_buildG_surjective (hG : G.IsTree) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F)
    (d : G.Dart)
    (prevY : ∀ d' : incomingDartFinset G d,
      Matrix (Fin (unitHankelBlock G T d'.1).rank) (Σ j : unitHankelFinset G d'.1, n j.1) F)
    (hsurj : ∀ d' : incomingDartFinset G d, Function.Surjective (prevY d').mulVec) :
    Function.Surjective (buildG hG T d prevY).mulVec := by
  classical
  intro z
  choose w hw using fun d' : incomingDartFinset G d ↦ hsurj d' (fun k ↦ z (Sum.inr ⟨d', k⟩))
  let u : (n d.fst) ⊕ (Σ d' : incomingDartFinset G d, Σ j : unitHankelFinset G d'.1, n j.1) → F
    | Sum.inl c => z (Sum.inl c)
    | Sum.inr ⟨d', q⟩ => w d' q
  refine ⟨u ∘ (partColEquiv hG d).symm, ?_⟩
  have hcomp : (buildG hG T d prevY) *ᵥ (u ∘ (partColEquiv hG d).symm) =
      (buildGRaw T d prevY) *ᵥ u := by
    ext a
    simp only [buildG, mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
    exact (partColEquiv hG d).symm.sum_comp (fun x ↦ buildGRaw T d prevY a x * u x)
  rw [hcomp]
  ext a
  rcases a with c | ⟨d', k⟩
  · simp [buildGRaw, u, mulVec, dotProduct, Fintype.sum_sum_type]
  · simp only [buildGRaw, mulVec, dotProduct, Fintype.sum_sum_type, of_apply, zero_mul,
      Finset.sum_const_zero, zero_add, u]
    rw [Fintype.sum_sigma, Fintype.sum_eq_single d' fun d₂ hd₂ ↦
      Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hd₂]]
    simp only [↓reduceDIte, finCongr_refl, Equiv.refl_apply]
    exact congrFun (hw d') k

private noncomputable def constructStepFn (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart)
    (rec : ∀ d' : G.Dart,
      (unitHankelFinset G d').card < (unitHankelFinset G d).card → StepPack T d') :
    StepPack T d :=
  let prev : ∀ d' : incomingDartFinset G d, StepPack T d'.1 := fun d' ↦
    rec d'.1 (card_unitHankelFinset_lt_of_incoming hG
      (mem_incomingDartFinset.mp d'.2).1 (mem_incomingDartFinset.mp d'.2).2)
  let F_d := buildF hG T d (fun d' ↦ (prev d').1.1)
  let G_d := buildG hG T d (fun d' ↦ (prev d').1.2.2)
  have hFG : F_d * G_d = unitHankelBlock G T d :=
    buildF_mul_buildG hG T d _ _ (fun d' ↦ (prev d').2.1)
  have hG_surj : Function.Surjective G_d.mulVec :=
    mulVec_buildG_surjective hG T d _ (fun d' ↦ (prev d').2.2)
  have hF_rank : F_d.rank = (unitHankelBlock G T d).rank := by
    rw [← hFG, rank_mul_eq_of_mulVec_surjective F_d G_d hG_surj]
  let hF_ex := F_d.exists_eq_mul_fin_rank
  let e := finCongr hF_rank
  let X_d := hF_ex.choose.submatrix id e.symm
  let Z_d := hF_ex.choose_spec.choose.submatrix e.symm id
  have hXZ : F_d = X_d * Z_d := by
    simpa [X_d, Z_d, submatrix_mul_equiv] using hF_ex.choose_spec.choose_spec
  have hZ_surj := mulVec_surjective_of_rank_eq X_d Z_d (hXZ ▸ hF_rank)
  ⟨(X_d, Z_d, Z_d * G_d), by rw [← Matrix.mul_assoc, ← hXZ, hFG], fun v ↦ by
    obtain ⟨u, hu⟩ := hZ_surj v; obtain ⟨w, hw⟩ := hG_surj u
    exact ⟨w, by rw [← Matrix.mulVec_mulVec, hw, hu]⟩⟩

private lemma constructStepFn_prop (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart)
    (rec : ∀ d' : G.Dart,
      (unitHankelFinset G d').card < (unitHankelFinset G d).card → StepPack T d') :
    let prev : ∀ d' : incomingDartFinset G d, StepPack T d'.1 := fun d' ↦
      rec d'.1 (card_unitHankelFinset_lt_of_incoming hG
        (mem_incomingDartFinset.mp d'.2).1 (mem_incomingDartFinset.mp d'.2).2)
    let cur := (constructStepFn hG T d rec).1
    cur.1 * cur.2.1 = buildF hG T d (fun d' ↦ (prev d').1.1) ∧
      cur.2.2 = cur.2.1 * buildG hG T d (fun d' ↦ (prev d').1.2.2) := by
  intro prev cur; dsimp only [cur, constructStepFn]; refine ⟨?_, rfl⟩
  let F_d := buildF hG T d (fun d' ↦ (prev d').1.1)
  have hspec : F_d =
      F_d.exists_eq_mul_fin_rank.choose * F_d.exists_eq_mul_fin_rank.choose_spec.choose :=
    F_d.exists_eq_mul_fin_rank.choose_spec.choose_spec
  symm; simpa [submatrix_mul_equiv] using hspec

private noncomputable def constructPack (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) : ∀ d : G.Dart, StepPack T d :=
  (InvImage.wf (fun d : G.Dart ↦ (unitHankelFinset G d).card) wellFounded_lt).fix
    (constructStepFn hG T)

private lemma constructPack_eq (hG : G.IsTree) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F)
    (d : G.Dart) :
    constructPack hG T d = constructStepFn hG T d (fun d' _ ↦ constructPack hG T d') :=
  (InvImage.wf (fun d : G.Dart ↦ (unitHankelFinset G d).card) wellFounded_lt).fix_eq
    (constructStepFn hG T) d

private noncomputable def rawGenerator (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    TSSGenerator G m n (fun d ↦ Fin (unitHankelBlock G T d).rank) F where
  diag k := sigmaBlock T k k
  inp d := of fun a c ↦ (constructPack hG T d).1.2.1 a (Sum.inl c)
  trans d_out d_in hd := if hne : d_in ≠ d_out.symm then
      of fun a b ↦ (constructPack hG T d_out).1.2.1 a
        (Sum.inr ⟨⟨d_in, mem_incomingDartFinset.mpr ⟨hd, hne⟩⟩, b⟩)
    else 0
  out d := of fun x b ↦ (constructPack hG T d).1.1
    ⟨⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩, x⟩ b

private lemma rawGenerator_walkInput_eq (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    (constructPack hG T d).1.2.2 = (rawGenerator hG T).unitHankelRight hG d := by
  classical
  refine (InvImage.wf (fun d : G.Dart ↦ (unitHankelFinset G d).card) wellFounded_lt).induction
    (C := fun d ↦ (constructPack hG T d).1.2.2 = (rawGenerator hG T).unitHankelRight hG d) d
    fun d ih ↦ ?_
  have hY : (constructPack hG T d).1.2.2 = (constructPack hG T d).1.2.1 *
      buildG hG T d (fun d' ↦ (constructPack hG T d'.1).1.2.2) := by
    rw [constructPack_eq hG T d]
    exact (constructStepFn_prop hG T d (fun d' _ ↦ constructPack hG T d')).2
  ext a q; obtain ⟨u, rfl⟩ := (partColEquiv (n := n) hG d).surjective q
  rcases u with c | ⟨d', ⟨j, c⟩⟩
  · have hcol : partColEquiv (n := n) hG d (Sum.inl c) =
        ⟨⟨d.fst, fst_mem_unitHankelFinset G d⟩, c⟩ := rfl
    rw [hY, Matrix.mul_apply]
    simp only [buildG, submatrix_apply, id_eq, Equiv.symm_apply_apply]
    simp [buildGRaw, rawGenerator, hcol, Fintype.sum_sum_type]
  · have hlt : (unitHankelFinset G d'.1).card < (unitHankelFinset G d).card :=
      card_unitHankelFinset_lt_of_incoming hG (mem_incomingDartFinset.mp d'.2).1
        (mem_incomingDartFinset.mp d'.2).2
    have ih_d := ih d'.1 hlt
    obtain ⟨_, htr⟩ := (rawGenerator hG T).trans_mul_unitHankelRight hG
      (mem_incomingDartFinset.mp d'.2).1 (mem_incomingDartFinset.mp d'.2).2
    have htr_entry := congrFun (congrFun htr a) ⟨j, c⟩
    rw [submatrix_apply, id_eq, ← ih_d, Matrix.mul_apply] at htr_entry
    have hrhs : (rawGenerator hG T).unitHankelRight hG d a
        (partColEquiv (n := n) hG d (Sum.inr ⟨d', ⟨j, c⟩⟩)) =
        ∑ j_1, (rawGenerator hG T).trans d d'.1 (mem_incomingDartFinset.mp d'.2).1 a j_1 *
          (constructPack hG T d'.1).1.2.2 j_1 ⟨j, c⟩ := htr_entry.symm
    rw [hrhs, hY, Matrix.mul_apply]
    simp only [buildG, submatrix_apply, id_eq, Equiv.symm_apply_apply, buildGRaw,
      Fintype.sum_sum_type, of_apply, mul_zero, Finset.sum_const_zero, zero_add,
      Fintype.sum_sigma]
    rw [Fintype.sum_eq_single d' fun d₁ hd₁ ↦
      Finset.sum_eq_zero fun k _ ↦ by simp [hd₁]]
    have hne : d'.1 ≠ d.symm := (mem_incomingDartFinset.mp d'.2).2
    simp [rawGenerator, hne]

private lemma rawGenerator_walkTransfer_eq_aux (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    ∀ (len : ℕ) (d : G.Dart) (i : V) (hi : i ∈ (unitHankelFinset G d)ᶜ),
      (hG.uniquePath d.snd i).length = len →
      ∀ (x : m i) (b : Fin (unitHankelBlock G T d).rank),
        (constructPack hG T d).1.1 ⟨⟨i, hi⟩, x⟩ b =
          (rawGenerator hG T).walkTransfer d rfl (hG.uniquePath d.snd i) x b
  | 0, d, i, hi, hlen, x, b => by
    have hdist : G.dist d.snd i = 0 := (hG.uniquePath_length_eq_dist d.snd i).symm.trans hlen
    have hi_eq : i = d.snd := (hG.connected.dist_eq_zero_iff.mp hdist).symm
    subst hi_eq
    rw [hG.uniquePath_self, TSSGenerator.walkTransfer_nil]
    rfl
  | len + 1, d, i, hi, hlen, x, b => by
    generalize hp : hG.uniquePath d.snd i = p
    have hp_path : p.IsPath := hp ▸ hG.uniquePath_isPath d.snd i
    rw [hp] at hlen
    cases p with
    | nil => simp at hlen
    | cons hadj q =>
      rename_i w
      have hq_len : q.length = len := Nat.succ.inj hlen
      have hq_eq : q = hG.uniquePath w i := hG.uniquePath_eq_of_isPath hp_path.of_cons
      let d_next : G.Dart := ⟨(d.snd, w), hadj⟩
      have hne : d ≠ d_next.symm := by
        intro heq
        have hfst : d.fst = w := congrArg (fun x : G.Dart ↦ x.fst) heq
        have hi_br : i ∈ G.bridgeReachSet d.snd d.fst :=
          (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            (hG.isBridge_of_adj d.adj) i).mpr
            (mem_unitHankelFinset_iff.not.mp (Finset.mem_compl.mp hi))
        have hw_supp : w ∈ (SimpleGraph.Walk.cons hadj q).support :=
          List.mem_cons_of_mem _ q.start_mem_support
        have hw_br : w ∈ G.bridgeReachSet d.snd d.fst :=
          (hG.isBridge_of_adj d.adj.symm).mem_bridgeReachSet_of_mem_support_of_isPath
            hp_path (G.self_mem_bridgeReachSet d.snd d.fst) hi_br hw_supp
        exact (hG.isBridge_of_adj d.adj.symm).notMem_bridgeReachSet (hfst ▸ hw_br)
      have hi_next : i ∈ (unitHankelFinset G d_next)ᶜ :=
        Finset.mem_compl.mpr (notMem_unitHankelFinset_of_cons_isPath hG hadj hp_path)
      have hX : (constructPack hG T d_next).1.1 * (constructPack hG T d_next).1.2.1 =
          buildF hG T d_next (fun d' ↦ (constructPack hG T d'.1).1.1) := by
        rw [constructPack_eq hG T d_next]
        exact (constructStepFn_prop hG T d_next (fun d' _ ↦ constructPack hG T d')).1
      let d_in : incomingDartFinset G d_next := ⟨d, mem_incomingDartFinset.mpr ⟨rfl, hne⟩⟩
      have hF_entry := congrFun (congrFun hX ⟨⟨i, hi_next⟩, x⟩) (Sum.inr ⟨d_in, b⟩)
      have hF_rhs : buildF hG T d_next (fun d' ↦ (constructPack hG T d'.1).1.1)
          ⟨⟨i, hi_next⟩, x⟩ (Sum.inr ⟨d_in, b⟩) =
          (constructPack hG T d).1.1 ⟨⟨i, hi⟩, x⟩ b := rfl
      rw [hF_rhs, Matrix.mul_apply] at hF_entry
      rw [← hF_entry, TSSGenerator.walkTransfer_cons, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ih_step := rawGenerator_walkTransfer_eq_aux hG T len d_next i hi_next
        (hq_eq ▸ hq_len) x k
      rw [← hq_eq] at ih_step
      have htr : (constructPack hG T d_next).1.2.1 k (Sum.inr ⟨d_in, b⟩) =
          (rawGenerator hG T).trans d_next d rfl k b := by
        simp [rawGenerator, hne, d_in]
      rw [ih_step, htr]

private lemma rawGenerator_walkTransfer_eq (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    (constructPack hG T d).1.1 = (rawGenerator hG T).unitHankelLeft hG d := by
  ext ⟨⟨i, hi⟩, x⟩ b
  exact rawGenerator_walkTransfer_eq_aux hG T (hG.uniquePath d.snd i).length d i hi rfl x b

private lemma rawGenerator_toMatrix (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    (rawGenerator hG T).toMatrix hG = T := by
  refine sigmaBlock_ext_iff.mpr fun i j ↦ ?_
  rw [TSSGenerator.sigmaBlock_toMatrix]
  generalize hp : hG.uniquePath j i = p
  have hp_path : p.IsPath := hp ▸ hG.uniquePath_isPath j i
  cases p with
  | nil => rfl
  | cons hadj q =>
    rename_i w
    let d : G.Dart := ⟨(j, w), hadj⟩
    have hq_eq : q = hG.uniquePath w i := hG.uniquePath_eq_of_isPath hp_path.of_cons
    have hi : i ∈ (unitHankelFinset G d)ᶜ :=
      Finset.mem_compl.mpr (notMem_unitHankelFinset_of_cons_isPath hG hadj hp_path)
    have hj : j ∈ unitHankelFinset G d := fst_mem_unitHankelFinset G d
    rw [TSSGenerator.evalWalk_cons, hq_eq]
    ext x c
    have hL : (rawGenerator hG T).walkTransfer d rfl (hG.uniquePath d.snd i) =
        of fun x' k ↦ (constructPack hG T d).1.1 ⟨⟨i, hi⟩, x'⟩ k := by
      ext x' k
      exact (congrFun (congrFun (rawGenerator_walkTransfer_eq hG T d) ⟨⟨i, hi⟩, x'⟩) k).symm
    have hR : (rawGenerator hG T).inp d =
        of fun k c' ↦ (constructPack hG T d).1.2.2 k ⟨⟨j, hj⟩, c'⟩ := by
      rw [← (rawGenerator hG T).unitHankelRight_fst hG d, ← rawGenerator_walkInput_eq hG T d]
    rw [hL, hR, Matrix.mul_apply]
    have hXY := congrFun (congrFun (constructPack hG T d).2.1 ⟨⟨i, hi⟩, x⟩) ⟨⟨j, hj⟩, c⟩
    rw [Matrix.mul_apply, unitHankelBlock_apply] at hXY
    simpa using hXY

/-- Every graph-partitioned matrix `T` over a finite tree `(G, hG)` admits a TSS generator `S`
with state spaces `Fin (unitHankelBlock G T d).rank` realizing `S.toMatrix hG = T`, matching
`sigmaBlock T` along the diagonal, vanishing on backtracking transitions `d.symm → d`, and having
injective left unit-Hankel factors and surjective right unit-Hankel factors. -/
theorem exists_tssGenerator_unitHankelBlock (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    ∃ S : TSSGenerator G m n (fun d ↦ Fin (unitHankelBlock G T d).rank) F,
      S.toMatrix hG = T ∧
      (∀ k : V, S.diag k = sigmaBlock T k k) ∧
      (∀ d : G.Dart, S.trans d d.symm rfl = 0) ∧
      (∀ d : G.Dart, Function.Injective (S.unitHankelLeft hG d).mulVec) ∧
      (∀ d : G.Dart, Function.Surjective (S.unitHankelRight hG d).mulVec) := by
  refine ⟨rawGenerator hG T, rawGenerator_toMatrix hG T, fun _ ↦ rfl,
    fun d ↦ by simp [rawGenerator], fun d ↦ ?_, fun d ↦ ?_⟩
  · have hfac := (rawGenerator hG T).unitHankelBlock_toMatrix_eq_mul hG d
    rw [rawGenerator_toMatrix hG T] at hfac
    have hrank_L : ((rawGenerator hG T).unitHankelLeft hG d).rank =
        Fintype.card (Fin (unitHankelBlock G T d).rank) :=
      rank_left_factor_eq (Fintype.card_fin _).symm hfac
    exact (rank_eq_card_iff_mulVec_injective ((rawGenerator hG T).unitHankelLeft hG d)).mp hrank_L
  · rw [← rawGenerator_walkInput_eq hG T d]
    exact (constructPack hG T d).2.2

/-- Canonical minimal TSS generator constructed from a dense graph-partitioned matrix `T` on a
finite tree `(G, hG)`, with dart state spaces `Fin (unitHankelBlock G T d).rank`. -/
noncomputable def constructTSSGenerator (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    TSSGenerator G m n (fun d ↦ Fin (unitHankelBlock G T d).rank) F :=
  (exists_tssGenerator_unitHankelBlock hG T).choose
theorem constructTSSGenerator_def (hG : G.IsTree) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    constructTSSGenerator hG T = (exists_tssGenerator_unitHankelBlock hG T).choose := rfl

/-- The TSS generator produced by `constructTSSGenerator hG T` exactly realizes `T`. -/
@[simp] theorem constructTSSGenerator_toMatrix (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    (constructTSSGenerator hG T).toMatrix hG = T :=
  (exists_tssGenerator_unitHankelBlock hG T).choose_spec.1
theorem constructTSSGenerator_rankProfile (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    (constructTSSGenerator hG T).rankProfile d = (unitHankelBlock G T d).rank := by simp
@[simp, grind =] theorem constructTSSGenerator_diag (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (k : V) :
    (constructTSSGenerator hG T).diag k = sigmaBlock T k k :=
  (exists_tssGenerator_unitHankelBlock hG T).choose_spec.2.1 k
@[simp, grind =] theorem constructTSSGenerator_trans_symm (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    (constructTSSGenerator hG T).trans d d.symm rfl = 0 :=
  (exists_tssGenerator_unitHankelBlock hG T).choose_spec.2.2.1 d

/-- Low-rank factorization of each unit Hankel block `unitHankelBlock G T d` into the constructed
output and input factors `unitHankelLeft` and `unitHankelRight`. -/
theorem constructTSSGenerator_unitHankelLeft_mul_unitHankelRight (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    (constructTSSGenerator hG T).unitHankelLeft hG d *
        (constructTSSGenerator hG T).unitHankelRight hG d = unitHankelBlock G T d := by
  simpa using ((constructTSSGenerator hG T).unitHankelBlock_toMatrix_eq_mul hG d).symm

/-- Each left unit-Hankel factor of `constructTSSGenerator hG T` has injective `mulVec` (full
column rank). -/
theorem constructTSSGenerator_mulVec_unitHankelLeft_injective (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    Function.Injective ((constructTSSGenerator hG T).unitHankelLeft hG d).mulVec :=
  (exists_tssGenerator_unitHankelBlock hG T).choose_spec.2.2.2.1 d

/-- Each right unit-Hankel factor of `constructTSSGenerator hG T` has surjective `mulVec` (full
row rank). -/
theorem constructTSSGenerator_mulVec_unitHankelRight_surjective (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    Function.Surjective ((constructTSSGenerator hG T).unitHankelRight hG d).mulVec :=
  (exists_tssGenerator_unitHankelBlock hG T).choose_spec.2.2.2.2 d

section RootedSpinnerIdentities

variable {hG : G.IsTree} {r k i j : V} (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F)

/-- Upsweep input spinner identity: `spinnerB` at child `k` with parent `j` equals the `k`-column
block of `unitHankelRight` on the upward dart `(k, j)`. -/
theorem constructTSSGenerator_spinnerB (hj : hG.IsChild r j k) :
    (constructTSSGenerator hG T).spinnerB hj =
      of fun a c ↦ (constructTSSGenerator hG T).unitHankelRight hG ⟨(k, j), hj.adj.symm⟩ a
        ⟨⟨k, fst_mem_unitHankelFinset G ⟨(k, j), hj.adj.symm⟩⟩, c⟩ := by
  rw [TSSGenerator.spinnerB_def, ← (constructTSSGenerator hG T).unitHankelRight_fst hG]

/-- Downsweep input spinner identity: `spinnerP` at parent `k` toward child `j` equals the
`k`-column block of `unitHankelRight` on the downward dart `(k, j)`. -/
theorem constructTSSGenerator_spinnerP (hj : hG.IsChild r k j) :
    (constructTSSGenerator hG T).spinnerP hj =
      of fun a c ↦ (constructTSSGenerator hG T).unitHankelRight hG ⟨(k, j), hj.adj⟩ a
        ⟨⟨k, fst_mem_unitHankelFinset G ⟨(k, j), hj.adj⟩⟩, c⟩ := by
  rw [TSSGenerator.spinnerP_def, ← (constructTSSGenerator hG T).unitHankelRight_fst hG]

/-- Upsweep output spinner identity: `spinnerC` at parent `k` from child `i` equals the `k`-row
block of `unitHankelLeft` on the upward dart `(i, k)`. -/
theorem constructTSSGenerator_spinnerC (hi : hG.IsChild r k i) :
    (constructTSSGenerator hG T).spinnerC hi =
      of fun x b ↦ (constructTSSGenerator hG T).unitHankelLeft hG ⟨(i, k), hi.adj.symm⟩
        ⟨⟨k, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG ⟨(i, k), hi.adj.symm⟩)⟩, x⟩
        b := by
  rw [TSSGenerator.spinnerC_def, ← (constructTSSGenerator hG T).unitHankelLeft_snd hG]

/-- Downsweep output spinner identity: `spinnerQ` at child `k` from parent `i` equals the `k`-row
block of `unitHankelLeft` on the downward dart `(i, k)`. -/
theorem constructTSSGenerator_spinnerQ (hi : hG.IsChild r i k) :
    (constructTSSGenerator hG T).spinnerQ hi =
      of fun x b ↦ (constructTSSGenerator hG T).unitHankelLeft hG ⟨(i, k), hi.adj⟩
        ⟨⟨k, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG ⟨(i, k), hi.adj⟩)⟩, x⟩ b := by
  rw [TSSGenerator.spinnerQ_def, ← (constructTSSGenerator hG T).unitHankelLeft_snd hG]

/-- Upsweep right-compression identity for `spinnerU` from child `j` through `k` to parent `i`. -/
theorem constructTSSGenerator_spinnerU_mul_unitHankelRight (hi : hG.IsChild r i k)
    (hj : hG.IsChild r k j) :
    ∃ hsub : unitHankelFinset G ⟨(j, k), hj.adj.symm⟩ ⊆ unitHankelFinset G ⟨(k, i), hi.adj.symm⟩,
      (constructTSSGenerator hG T).spinnerU hi hj *
          (constructTSSGenerator hG T).unitHankelRight hG ⟨(j, k), hj.adj.symm⟩ =
        ((constructTSSGenerator hG T).unitHankelRight hG ⟨(k, i), hi.adj.symm⟩).submatrix id
          (fun q ↦ ⟨⟨q.1.1, hsub q.1.2⟩, q.2⟩) := by
  rw [TSSGenerator.spinnerU_def]
  refine (constructTSSGenerator hG T).trans_mul_unitHankelRight hG rfl fun heq ↦ ?_
  have hji : j = i := congrArg (fun x : G.Dart ↦ x.fst) heq
  exact isChild_asymm hi (hji ▸ hj)

/-- Upsweep left-compression identity for `spinnerU` from child `j` through `k` to parent `i`. -/
theorem constructTSSGenerator_unitHankelLeft_mul_spinnerU (hi : hG.IsChild r i k)
    (hj : hG.IsChild r k j) :
    ∃ hsub : (unitHankelFinset G ⟨(k, i), hi.adj.symm⟩)ᶜ ⊆
        (unitHankelFinset G ⟨(j, k), hj.adj.symm⟩)ᶜ,
      (constructTSSGenerator hG T).unitHankelLeft hG ⟨(k, i), hi.adj.symm⟩ *
          (constructTSSGenerator hG T).spinnerU hi hj =
        ((constructTSSGenerator hG T).unitHankelLeft hG ⟨(j, k), hj.adj.symm⟩).submatrix
          (fun p ↦ ⟨⟨p.1.1, hsub p.1.2⟩, p.2⟩) id := by
  rw [TSSGenerator.spinnerU_def]
  refine (constructTSSGenerator hG T).unitHankelLeft_mul_trans hG rfl fun heq ↦ ?_
  have hji : j = i := congrArg (fun x : G.Dart ↦ x.fst) heq
  exact isChild_asymm hi (hji ▸ hj)

/-- Diagonal sibling transfer `spinnerV` from a child `i` back to itself vanishes in
`constructTSSGenerator hG T`. -/
@[simp]
theorem constructTSSGenerator_spinnerV_self (hi : hG.IsChild r k i) :
    (constructTSSGenerator hG T).spinnerV hi hi = 0 := by
  rw [TSSGenerator.spinnerV_def]
  exact constructTSSGenerator_trans_symm hG T ⟨(k, i), hi.adj⟩

/-- Downsweep right-compression identity for `spinnerV` between distinct sibling children `j ≠ i`
of `k`. -/
theorem constructTSSGenerator_spinnerV_mul_unitHankelRight (hi : hG.IsChild r k i)
    (hj : hG.IsChild r k j) (hne : j ≠ i) :
    ∃ hsub : unitHankelFinset G ⟨(j, k), hj.adj.symm⟩ ⊆ unitHankelFinset G ⟨(k, i), hi.adj⟩,
      (constructTSSGenerator hG T).spinnerV hi hj *
          (constructTSSGenerator hG T).unitHankelRight hG ⟨(j, k), hj.adj.symm⟩ =
        ((constructTSSGenerator hG T).unitHankelRight hG ⟨(k, i), hi.adj⟩).submatrix id
          (fun q ↦ ⟨⟨q.1.1, hsub q.1.2⟩, q.2⟩) := by
  rw [TSSGenerator.spinnerV_def]
  exact (constructTSSGenerator hG T).trans_mul_unitHankelRight hG rfl fun heq ↦
    hne (congrArg (fun x : G.Dart ↦ x.fst) heq)

/-- Downsweep left-compression identity for `spinnerV` between distinct sibling children `j ≠ i`
of `k`. -/
theorem constructTSSGenerator_unitHankelLeft_mul_spinnerV (hi : hG.IsChild r k i)
    (hj : hG.IsChild r k j) (hne : j ≠ i) :
    ∃ hsub : (unitHankelFinset G ⟨(k, i), hi.adj⟩)ᶜ ⊆
        (unitHankelFinset G ⟨(j, k), hj.adj.symm⟩)ᶜ,
      (constructTSSGenerator hG T).unitHankelLeft hG ⟨(k, i), hi.adj⟩ *
          (constructTSSGenerator hG T).spinnerV hi hj =
        ((constructTSSGenerator hG T).unitHankelLeft hG ⟨(j, k), hj.adj.symm⟩).submatrix
          (fun p ↦ ⟨⟨p.1.1, hsub p.1.2⟩, p.2⟩) id := by
  rw [TSSGenerator.spinnerV_def]
  exact (constructTSSGenerator hG T).unitHankelLeft_mul_trans hG rfl fun heq ↦
    hne (congrArg (fun x : G.Dart ↦ x.fst) heq)

/-- Downsweep right-compression identity for `spinnerW` from grandparent `j` through `k` to child
`i`. -/
theorem constructTSSGenerator_spinnerW_mul_unitHankelRight (hi : hG.IsChild r k i)
    (hj : hG.IsChild r j k) :
    ∃ hsub : unitHankelFinset G ⟨(j, k), hj.adj⟩ ⊆ unitHankelFinset G ⟨(k, i), hi.adj⟩,
      (constructTSSGenerator hG T).spinnerW hi hj *
          (constructTSSGenerator hG T).unitHankelRight hG ⟨(j, k), hj.adj⟩ =
        ((constructTSSGenerator hG T).unitHankelRight hG ⟨(k, i), hi.adj⟩).submatrix id
          (fun q ↦ ⟨⟨q.1.1, hsub q.1.2⟩, q.2⟩) := by
  rw [TSSGenerator.spinnerW_def]
  refine (constructTSSGenerator hG T).trans_mul_unitHankelRight hG rfl fun heq ↦ ?_
  have hji : j = i := congrArg (fun x : G.Dart ↦ x.fst) heq
  exact isChild_asymm hi (hji ▸ hj)

/-- Downsweep left-compression identity for `spinnerW` from grandparent `j` through `k` to child
`i`. -/
theorem constructTSSGenerator_unitHankelLeft_mul_spinnerW (hi : hG.IsChild r k i)
    (hj : hG.IsChild r j k) :
    ∃ hsub : (unitHankelFinset G ⟨(k, i), hi.adj⟩)ᶜ ⊆ (unitHankelFinset G ⟨(j, k), hj.adj⟩)ᶜ,
      (constructTSSGenerator hG T).unitHankelLeft hG ⟨(k, i), hi.adj⟩ *
          (constructTSSGenerator hG T).spinnerW hi hj =
        ((constructTSSGenerator hG T).unitHankelLeft hG ⟨(j, k), hj.adj⟩).submatrix
          (fun p ↦ ⟨⟨p.1.1, hsub p.1.2⟩, p.2⟩) id := by
  rw [TSSGenerator.spinnerW_def]
  refine (constructTSSGenerator hG T).unitHankelLeft_mul_trans hG rfl fun heq ↦ ?_
  have hji : j = i := congrArg (fun x : G.Dart ↦ x.fst) heq
  exact isChild_asymm hi (hji ▸ hj)

end RootedSpinnerIdentities

end TopologicalConstruction

/-! ## Section 3. Universality Theorem, Rank-Profile Minimality, and GIRS Equivalence -/

section UniversalityAndGIRS

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
  {G : SimpleGraph V} {m n : V → Type*} [∀ j, Fintype (n j)]

/-- **TSS Universality (Existence)**: every graph-partitioned matrix `T` over a finite tree
`(G, hG)` admits a TSS representation with rank profile `d ↦ (unitHankelBlock G T d).rank`. -/
theorem exists_isTSSWithRankProfile_unitHankelBlock (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    IsTSSWithRankProfile G hG T (fun d ↦ (unitHankelBlock G T d).rank) :=
  isTSSWithRankProfile_iff.mpr ⟨constructTSSGenerator hG T, constructTSSGenerator_toMatrix hG T⟩

/-- **Exact Characterization of Valid TSS Rank Profiles**: over a finite tree `(G, hG)`, a
graph-partitioned matrix `T` admits a TSS representation with rank profile `ρ` if and only if
`(unitHankelBlock G T d).rank ≤ ρ d` for every dart `d : G.Dart`. -/
theorem isTSSWithRankProfile_iff_forall_rank_le (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (ρ : G.Dart → ℕ) :
    IsTSSWithRankProfile G hG T ρ ↔ ∀ d : G.Dart, (unitHankelBlock G T d).rank ≤ ρ d :=
  ⟨fun hT ↦ hT.unitHankelBlock_rank_le,
    fun hle ↦ (exists_isTSSWithRankProfile_unitHankelBlock hG T).mono hle⟩

/-- **TSS Universality and Pointwise Minimality**: every graph-partitioned matrix `T` over a
finite tree `(G, hG)` admits a TSS representation at the unit-Hankel rank profile
`d ↦ (unitHankelBlock G T d).rank`, and every valid TSS rank profile `ρ'` for `T` dominates it
pointwise across all darts. -/
theorem exists_minimal_isTSSWithRankProfile (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) :
    IsTSSWithRankProfile G hG T (fun d ↦ (unitHankelBlock G T d).rank) ∧
      ∀ ρ' : G.Dart → ℕ, IsTSSWithRankProfile G hG T ρ' →
        ∀ d : G.Dart, (unitHankelBlock G T d).rank ≤ ρ' d :=
  ⟨exists_isTSSWithRankProfile_unitHankelBlock hG T, fun _ hT ↦ hT.unitHankelBlock_rank_le⟩

/-- **Unit-Hankel Characterization of GIRS**: over a finite tree `(G, hG)`, `HasGIRS G T c` holds
for an arbitrary real constant `c : ℝ` if and only if every unit Hankel block of `T` has rank at
most `c`. -/
theorem hasGIRS_iff_forall_unitHankelBlock_rank_le (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) {c : ℝ} :
    HasGIRS G T c ↔ ∀ d : G.Dart, ((unitHankelBlock G T d).rank : ℝ) ≤ c := by
  refine ⟨fun hgirs d ↦ ?_, fun hle ↦ ?_⟩
  · have hA := hasGIRS_iff.mp hgirs (unitHankelFinset G d)
    rw [← unitHankelBlock_def, borderDartCount_unitHankelFinset hG d] at hA
    simpa using hA
  · exact (exists_isTSSWithRankProfile_unitHankelBlock hG T).hasGIRS_of_le hle

/-- **GIRS Equivalence with Bounded TSS Rank Profiles**: over a finite tree `(G, hG)` and for any
real constant `c : ℝ`, a graph-partitioned matrix `T` satisfies `HasGIRS G T c` if and only if `T`
admits a TSS representation whose rank profile is bounded pointwise by `c`. -/
theorem hasGIRS_iff_exists_isTSSWithRankProfile (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) F) {c : ℝ} :
    HasGIRS G T c ↔
      ∃ ρ : G.Dart → ℕ, IsTSSWithRankProfile G hG T ρ ∧ ∀ d : G.Dart, (ρ d : ℝ) ≤ c := by
  rw [hasGIRS_iff_forall_unitHankelBlock_rank_le hG T]
  refine ⟨fun hle ↦ ⟨fun d ↦ (unitHankelBlock G T d).rank,
    exists_isTSSWithRankProfile_unitHankelBlock hG T, hle⟩, ?_⟩
  rintro ⟨ρ, hT, hρ⟩ d
  exact (Nat.cast_le.mpr (hT.unitHankelBlock_rank_le d)).trans (hρ d)

end UniversalityAndGIRS

/-! ## Section 4. Concrete non-degenerate Witnesses over `ℚ` on `SimpleGraph.pathGraph 3` -/

section Witnesses

/-- Concrete dense graph-partitioned matrix over `ℚ` on `SimpleGraph.pathGraph 3` with `Fin 2`
block sizes, placing `1` in the `(0, 0)` entry of every `(i, j)` block so that all blocks
(including distance-`2` endpoint blocks) are nonzero while every unit Hankel block has rank `1`. -/
def pathGraphThreeDenseWitness :
    Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ :=
  ofSigmaBlocks fun _ _ ↦ of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0

theorem pathGraphThreeDenseWitness_def :
    pathGraphThreeDenseWitness =
      ofSigmaBlocks fun (_ _ : Fin 3) ↦ of fun (r c : Fin 2) ↦ if r = 0 ∧ c = 0 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem pathGraphThreeDenseWitness_apply (p q : Σ _ : Fin 3, Fin 2) :
    pathGraphThreeDenseWitness p q = if p.2 = 0 ∧ q.2 = 0 then 1 else 0 := rfl

/-- Every unit Hankel block of `pathGraphThreeDenseWitness` on `SimpleGraph.pathGraph 3` has exact
rank `1`. -/
theorem unitHankelBlock_rank_pathGraphThreeDenseWitness (d : (SimpleGraph.pathGraph 3).Dart) :
    (unitHankelBlock (SimpleGraph.pathGraph 3) pathGraphThreeDenseWitness d).rank = 1 := by
  let hG : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  let H := unitHankelBlock (SimpleGraph.pathGraph 3) pathGraphThreeDenseWitness d
  have hle : H.rank ≤ 1 := by
    rw [rank_le_iff_exists_eq_mul]
    refine ⟨of fun p _ ↦ if p.2 = 0 then 1 else 0,
      of fun _ q ↦ if q.2 = 0 then 1 else 0, ?_⟩
    ext p q
    simp only [H, unitHankelBlock_apply, pathGraphThreeDenseWitness_apply, Matrix.mul_apply,
      Fin.sum_univ_one, of_apply]
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0 <;> simp [hp, hq]
  have hpos : 1 ≤ H.rank := by
    by_contra hlt
    have hr0 : H.rank ≤ 0 := by omega
    obtain ⟨L, R_mat, hLR⟩ := (rank_le_iff_exists_eq_mul H 0).mp hr0
    let p₀ : Σ i : ((unitHankelFinset (SimpleGraph.pathGraph 3) d)ᶜ : Finset (Fin 3)), Fin 2 :=
      ⟨⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩, 0⟩
    let q₀ : Σ j : unitHankelFinset (SimpleGraph.pathGraph 3) d, Fin 2 :=
      ⟨⟨d.fst, fst_mem_unitHankelFinset (SimpleGraph.pathGraph 3) d⟩, 0⟩
    have hval : H p₀ q₀ = 0 := by simp [hLR]
    have hone : H p₀ q₀ = 1 := by simp [H, p₀, q₀]
    linarith
  exact le_antisymm hle hpos

/-- Complete non-degenerate witness over `ℚ` on `SimpleGraph.pathGraph 3` with `Fin 2` block sizes
exercising `constructTSSGenerator`, exact unit-Hankel `rankProfile = 1`, `HasGIRS` at `c = 1`, and
negative sharpness (`¬ IsTSSWithRankProfile` whenever any dart rank drops to `0`, and
`¬ HasGIRS` at `c = 1 / 2`). -/
theorem constructTSSGenerator_pathGraphThreeDenseWitness_spec :
    let hG : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let S := constructTSSGenerator hG pathGraphThreeDenseWitness
    pathGraphThreeDenseWitness ⟨2, 0⟩ ⟨0, 0⟩ = 1 ∧
      S.toMatrix hG = pathGraphThreeDenseWitness ∧
      (∀ d : (SimpleGraph.pathGraph 3).Dart, S.rankProfile d = 1) ∧
      IsTSSWithRankProfile (SimpleGraph.pathGraph 3) hG pathGraphThreeDenseWitness (fun _ ↦ 1) ∧
      HasGIRS (SimpleGraph.pathGraph 3) pathGraphThreeDenseWitness 1 ∧
      (∀ (ρ : (SimpleGraph.pathGraph 3).Dart → ℕ) (d : (SimpleGraph.pathGraph 3).Dart),
        ρ d = 0 → ¬ IsTSSWithRankProfile (SimpleGraph.pathGraph 3) hG
          pathGraphThreeDenseWitness ρ) ∧
      ¬ HasGIRS (SimpleGraph.pathGraph 3) pathGraphThreeDenseWitness (1 / 2) := by
  intro hG S
  have hr := unitHankelBlock_rank_pathGraphThreeDenseWitness
  have hTSS : IsTSSWithRankProfile (SimpleGraph.pathGraph 3) hG pathGraphThreeDenseWitness
      (fun _ ↦ 1) :=
    (isTSSWithRankProfile_iff_forall_rank_le hG pathGraphThreeDenseWitness _).mpr fun d ↦ by
      rw [hr d]
  have hGIRS : HasGIRS (SimpleGraph.pathGraph 3) pathGraphThreeDenseWitness 1 :=
    (hasGIRS_iff_forall_unitHankelBlock_rank_le hG pathGraphThreeDenseWitness).mpr fun d ↦ by
      rw [hr d]; norm_num
  refine ⟨by simp, constructTSSGenerator_toMatrix hG pathGraphThreeDenseWitness,
    fun d ↦ by rw [constructTSSGenerator_rankProfile, hr d], hTSS, hGIRS,
    fun ρ d hd hρ ↦ ?_, fun hgirs ↦ ?_⟩
  · have hle := hρ.unitHankelBlock_rank_le d; rw [hr d, hd] at hle; omega
  · let d₀ : (SimpleGraph.pathGraph 3).Dart :=
      ⟨(0, 1), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
    have hbound :=
      (hasGIRS_iff_forall_unitHankelBlock_rank_le hG pathGraphThreeDenseWitness).mp hgirs d₀
    rw [hr d₀] at hbound; norm_num at hbound

end Witnesses

end Papers.arxiv_2402_13381
