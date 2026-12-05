module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2412_17468.PersistenceDiagram

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-Dimensional Graph Persistence Homology and Edge-Weight Reconstruction

This module establishes the 1-dimensional persistent homology structure of edge-weighted simple
graphs (`graphComplex G` with zero vertex weights and strictly positive edge weights), proving
the Euler-Poincare relation on sublevel complexes, exact vertex and connected-component counts
in degree-0 persistence, positivity and essentiality of degree-1 persistence classes, and
complete reconstruction of the multiset of edge weights from the degree-0 and degree-1
persistence diagrams.

## Main declarations

- `zmodTwoHomologyZeroGraphComplexEquiv`, `finrank_zmodTwoHomology_zero_graphComplex`:
  `ZMod 2`-linear isomorphism `H_0(graphComplex G; ZMod 2) ≃ₗ (G.ConnectedComponent → ZMod 2)`
  and dimension formula `finrank H_0 = Nat.card G.ConnectedComponent`.
- `surjective_zmodTwoHomology_zero_weightSublevel`, `persistentSimplicialBetti_graphComplex_zero`:
  surjectivity of sublevel inclusions on `H_0` and terminal-scale invariance of degree-0
  persistent Betti numbers.
- `injective_zmodTwoHomology_one_weightSublevel`, `persistentSimplicialBetti_graphComplex_one`:
  injectivity of sublevel inclusions on `H_1` and initial-scale invariance of degree-1
  persistent Betti numbers.
- `fst_eq_zero_of_mem_persistenceDiagram_zero`, `card_persistenceDiagram_zero`,
  `count_top_persistenceDiagram_zero`, `card_filter_ne_top_persistenceDiagram_zero`,
  `snd_eq_top_and_fst_pos_of_mem_persistenceDiagram_one`: structural characterization of points in
  the degree-0 and degree-1 persistence diagrams of `(graphComplex G, w)`.
- `count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset`,
  `edgeWeights_multiset_eq_of_persistenceDiagram_eq`: exact edge-weight multiplicity formula and
  multiset reconstruction of edge weights from `(PD_0, PD_1)`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 4.2: persistent homology and
  edge-weight multiset reconstruction lemmas supporting Lemma `\ref{lem:core}` and Theorem
  `\ref{thm:wl_vr_comparison}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators
open CategoryTheory
open PreAbstractSimplicialComplex

namespace Papers.arxiv_2412_17468

/-! ### 1-dimensional graph persistence structure and edge-weight reconstruction -/

section GraphPersistence

private lemma orderEmbOfFin_last' {s : Finset ℝ} {m : ℕ} (hcard : s.card = m + 1) :
    s.orderEmbOfFin hcard (Fin.last m) = s.max' (Finset.card_pos.mp (by omega)) := by
  have h : Fin.last m = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ := rfl
  rw [h, Finset.orderEmbOfFin_last hcard (Nat.succ_pos m)]

private lemma orderEmbOfFin_zero' {s : Finset ℝ} {m : ℕ} (hcard : s.card = m + 1) :
    s.orderEmbOfFin hcard 0 = s.min' (Finset.card_pos.mp (by omega)) := by
  have h : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
  rw [h, Finset.orderEmbOfFin_zero hcard (Nat.succ_pos m)]

private lemma betti_congr_endpoints {V : Type*} (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    K.persistentSimplicialBetti hw k h₁ = K.persistentSimplicialBetti hw k h₂ := by
  subst ha hb; rfl

private lemma persistenceDiagramOnFinset_eq_gridDiagram {V : Type*}
    (K : PreAbstractSimplicialComplex V) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w)
    (k : ℕ) {S : Finset ℝ} (hS : S.Nonempty) {m : ℕ} (hcard : S.card = m + 1) :
    persistenceDiagramOnFinset K w hw k S hS =
      gridDiagram K w hw k (S.orderEmbOfFin hcard) (S.orderEmbOfFin hcard).monotone := by
  rw [persistenceDiagramOnFinset_def]; dsimp only
  generalize_proofs hcard'
  have hm : S.card - 1 = m := by omega
  subst hm; rfl

private lemma multiset_count_finset_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Multiset β) (b : β) :
    Multiset.count b (∑ x ∈ s, f x) = ∑ x ∈ s, Multiset.count b (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

private lemma multiset_filter_finset_sum {α β : Type*} (p : β → Prop)
    [DecidablePred p] (s : Finset α) (f : α → Multiset β) :
    (∑ x ∈ s, f x).filter p = ∑ x ∈ s, (f x).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma finite_of_graphComplex_faces_finite {V : Type*} (G : SimpleGraph V)
    (hK : (graphComplex G).faces.Finite) : Finite V := by
  have : Finite (graphComplex G).faces := hK.to_subtype
  exact Finite.of_injective
    (fun v : V ↦ (⟨{v}, mem_graphComplex_iff_set.mpr (Or.inl ⟨v, rfl⟩)⟩ :
      (graphComplex G).faces))
    (fun _ _ h ↦ Finset.singleton_inj.mp (congrArg Subtype.val h))

private noncomputable def hZeroEquiv {V : Type*} (L : PreAbstractSimplicialComplex V) :
    ((zmodTwoHomologyFunctor V 0).obj L) ≃ₗ[ZMod 2]
      (L.ZModTwoChain 0 ⧸ LinearMap.range (L.zmodTwoBoundary 0)) := by
  let e₁ := L.zmodTwoChainComplex.isoHomologyι₀
  let iso₀ := L.zmodTwoChainComplex.isoSc' 1 0 0 (by simp) (by simp)
  let e₂ := ShortComplex.opcyclesMapIso iso₀
  let e₃ : (L.zmodTwoChainComplex.sc' 1 0 0).opcycles ≅
      ModuleCat.of (ZMod 2)
        (L.ZModTwoChain 0 ⧸ LinearMap.range (L.zmodTwoChainComplex.sc' 1 0 0).f.hom) :=
    (L.zmodTwoChainComplex.sc' 1 0 0).moduleCatOpcyclesIso
  have hf_eq : (L.zmodTwoChainComplex.sc' 1 0 0).f = ModuleCat.ofHom (L.zmodTwoBoundary 0) := by
    change L.zmodTwoChainComplex.d (0 + 1) 0 = _
    simp only [zmodTwoChainComplex_def, ChainComplex.of_d]
  have hrange : LinearMap.range (L.zmodTwoChainComplex.sc' 1 0 0).f.hom =
      LinearMap.range (L.zmodTwoBoundary 0) := by rw [hf_eq]; rfl
  exact ((e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv).trans (Submodule.quotEquivOfEq _ _ hrange)

private noncomputable def hOneEquivOfIsEmptyTwo {V : Type*} (L : PreAbstractSimplicialComplex V)
    (h2 : IsEmpty (L.Simplex 2)) :
    ((zmodTwoHomologyFunctor V 1).obj L) ≃ₗ[ZMod 2] LinearMap.ker (L.zmodTwoBoundary 0) := by
  have : Subsingleton (L.ZModTwoChain 2) := inferInstance
  have hb1 : L.zmodTwoBoundary 1 = 0 := LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x (0 : L.ZModTwoChain 2), map_zero, LinearMap.zero_apply]
  have hd21 : L.zmodTwoChainComplex.d 2 1 = 0 := by
    change L.zmodTwoChainComplex.d (1 + 1) 1 = 0
    simp only [zmodTwoChainComplex_def, ChainComplex.of_d, hb1]; rfl
  let e₁ := (L.zmodTwoChainComplex.isoHomologyπ 2 1 (by simp) hd21).symm
  let iso₁ := L.zmodTwoChainComplex.isoSc' 2 1 0 (by simp) (by simp)
  let e₂ := ShortComplex.cyclesMapIso iso₁
  let e₃ : (L.zmodTwoChainComplex.sc' 2 1 0).cycles ≅
      ModuleCat.of (ZMod 2) (LinearMap.ker (L.zmodTwoChainComplex.sc' 2 1 0).g.hom) :=
    (L.zmodTwoChainComplex.sc' 2 1 0).moduleCatCyclesIso
  have hg_eq : (L.zmodTwoChainComplex.sc' 2 1 0).g = ModuleCat.ofHom (L.zmodTwoBoundary 0) := by
    change L.zmodTwoChainComplex.d (0 + 1) 0 = _
    simp only [zmodTwoChainComplex_def, ChainComplex.of_d]
  have hker : LinearMap.ker (L.zmodTwoChainComplex.sc' 2 1 0).g.hom =
      LinearMap.ker (L.zmodTwoBoundary 0) := by rw [hg_eq]; rfl
  exact ((e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv).trans (LinearEquiv.ofEq _ _ hker)

private lemma finrank_zmodTwoChain {V : Type*} (L : PreAbstractSimplicialComplex V) (k : ℕ)
    [Fintype (L.Simplex k)] :
    Module.finrank (ZMod 2) (L.ZModTwoChain k) = Fintype.card (L.Simplex k) := by
  rw [(Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (L.Simplex k)).finrank_eq,
    Module.finrank_pi]

private lemma euler_poincare_one_dim {V : Type*} (L : PreAbstractSimplicialComplex V)
    [Fintype (L.Simplex 0)] [Fintype (L.Simplex 1)] (h2 : IsEmpty (L.Simplex 2)) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 0).obj L) +
      Fintype.card (L.Simplex 1) =
    Fintype.card (L.Simplex 0) +
      Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 1).obj L) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (L.zmodTwoBoundary 0)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (L.zmodTwoBoundary 0))
  rw [(hZeroEquiv L).finrank_eq, (hOneEquivOfIsEmptyTwo L h2).finrank_eq]
  have hc0 := finrank_zmodTwoChain L 0
  have hc1 : Module.finrank (ZMod 2) (L.ZModTwoChain (0 + 1)) = Fintype.card (L.Simplex 1) :=
    finrank_zmodTwoChain L 1
  omega

private noncomputable def vertexEquivSimplexZero {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    V ≃ (graphComplex G).Simplex 0 where
  toFun v := ⟨{v}, mem_graphComplex_iff.mpr (Or.inl ⟨v, rfl⟩), Finset.card_singleton v⟩
  invFun σ := (Finset.card_eq_one.mp σ.2.2).choose
  left_inv v := Finset.singleton_inj.mp
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  right_inv σ := Subtype.ext (Finset.card_eq_one.mp σ.2.2).choose_spec.symm

private noncomputable def vertexEquivSublevelZero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {w : Finset V → ℝ} (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) {a : ℝ} (ha : 0 ≤ a) :
    V ≃ ((graphComplex G).weightSublevel hw a).Simplex 0 where
  toFun v :=
    ⟨{v}, ⟨mem_graphComplex_iff.mpr (Or.inl ⟨v, rfl⟩), by rw [hw_vert v]; exact ha⟩,
      Finset.card_singleton v⟩
  invFun σ := (Finset.card_eq_one.mp σ.2.2).choose
  left_inv v := Finset.singleton_inj.mp
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  right_inv σ := Subtype.ext (Finset.card_eq_one.mp σ.2.2).choose_spec.symm

/-- For `0 ≤ a ≤ b`, the sublevel inclusion `(graphComplex G).weightSublevel hw a ≤
(graphComplex G).weightSublevel hw b` induces a surjective map on degree-0 `ZMod 2`-homology. -/
theorem surjective_zmodTwoHomology_zero_weightSublevel {V : Type*}
    (G : SimpleGraph V) (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Function.Surjective
      (((zmodTwoHomologyFunctor V 0).map
        (homOfLE ((graphComplex G).weightSublevel_mono hw hab))).hom) := by
  classical
  let h_ab := (graphComplex G).weightSublevel_mono hw hab
  let φ := zmodTwoChainComplexMap h_ab
  have hsurj_sim : Function.Surjective (Simplex.mapOfLE h_ab (k := 0)) := by
    intro τ
    let v := (vertexEquivSublevelZero G hw hw_vert (ha.trans hab)).symm τ
    refine ⟨vertexEquivSublevelZero G hw hw_vert ha v, Subtype.ext ?_⟩
    exact congrArg Subtype.val
      ((vertexEquivSublevelZero G hw hw_vert (ha.trans hab)).apply_symm_apply τ)
  have hsurj_chain : Function.Surjective (zmodTwoChainMap h_ab 0) := by
    intro c
    refine ⟨∑ τ ∈ c.support, Finsupp.single (hsurj_sim τ).choose (c τ), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [zmodTwoChainMap_single, (hsurj_sim τ).choose_spec]
  have hepi_f : Epi (φ.f 0) := (ModuleCat.epi_iff_surjective _).mpr hsurj_chain
  have hepi_h : Epi (HomologicalComplex.homologyMap φ 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel φ 0 fun j ↦ by simp [ComplexShape.down_Rel]
  exact (ModuleCat.epi_iff_surjective _).mp hepi_h

/-- For `0 ≤ a ≤ b`, the degree-0 persistent Betti number of `(graphComplex G, w)` depends only
on the terminal scale `b`. -/
theorem persistentSimplicialBetti_graphComplex_zero {V : Type*}
    (G : SimpleGraph V) (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (graphComplex G).persistentSimplicialBetti hw 0 hab =
      Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor V 0).obj ((graphComplex G).weightSublevel hw b)) := by
  rw [persistentSimplicialBetti_def, CategoryTheory.persistentBetti_def,
    CategoryTheory.persistentSubmodule_def]
  have htop : LinearMap.range
      (((graphComplex G).persistentHomologyDiagram hw 0).map (homOfLE hab)).hom = ⊤ :=
    LinearMap.range_eq_top.mpr
      (surjective_zmodTwoHomology_zero_weightSublevel G w hw hw_vert ha hab)
  rw [htop, finrank_top]
  rfl

private lemma zmodTwoBoundaryCell_edge {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (σ : (graphComplex G).Simplex 1) {u v : V} (huv : u ≠ v) (hσ : σ.1 = {u, v}) :
    (graphComplex G).zmodTwoBoundaryCell σ =
      Finsupp.single (vertexEquivSimplexZero G v) 1 +
        Finsupp.single (vertexEquivSimplexZero G u) 1 := by
  rw [zmodTwoBoundaryCell_def]
  have hu : u ∈ σ.1 := by simp [hσ]
  have hv : v ∈ σ.1 := by simp [hσ]
  have hatt : σ.1.attach = {⟨u, hu⟩, ⟨v, hv⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
    have hx' : x ∈ ({u, v} : Finset V) := hσ ▸ hx
    simpa using hx'
  have hne : (⟨u, hu⟩ : {x // x ∈ σ.1}) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
  rw [hatt, Finset.sum_pair hne]
  have heu : Simplex.eraseVertex σ hu = vertexEquivSimplexZero G v := by
    apply Subtype.ext; ext x
    simp only [Simplex.coe_eraseVertex, vertexEquivSimplexZero, Finset.mem_erase, hσ,
      Finset.mem_insert, Finset.mem_singleton]; grind
  have hev : Simplex.eraseVertex σ hv = vertexEquivSimplexZero G u := by
    apply Subtype.ext; ext x
    simp only [Simplex.coe_eraseVertex, vertexEquivSimplexZero, Finset.mem_erase, hσ,
      Finset.mem_insert, Finset.mem_singleton]; grind
  rw [heu, hev]

private lemma single_sub_single_mem_range_of_walk {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) :
    Finsupp.single (vertexEquivSimplexZero G v) (1 : ZMod 2) -
      Finsupp.single (vertexEquivSimplexZero G u) 1 ∈
      LinearMap.range ((graphComplex G).zmodTwoBoundary 0) := by
  induction p with
  | nil => rw [sub_self]; exact Submodule.zero_mem _
  | @cons u w v hadj q ih =>
    let σ : (graphComplex G).Simplex 1 :=
      ⟨{u, w}, mem_graphComplex_iff.mpr (Or.inr ⟨u, w, hadj, rfl⟩), Finset.card_pair hadj.ne⟩
    have hneg_chain : ∀ c : (graphComplex G).ZModTwoChain 0, -c = c := fun c ↦ by
      rw [← neg_one_smul (ZMod 2) c, show (-1 : ZMod 2) = 1 from rfl, one_smul]
    have hb : (graphComplex G).zmodTwoBoundary 0 (Finsupp.single σ 1) =
        Finsupp.single (vertexEquivSimplexZero G w) 1 -
          Finsupp.single (vertexEquivSimplexZero G u) 1 := by
      rw [zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_edge G σ hadj.ne rfl,
        sub_eq_add_neg, hneg_chain]
    have hsum := Submodule.add_mem _ ih ⟨Finsupp.single σ 1, hb⟩
    have heq : (Finsupp.single (vertexEquivSimplexZero G v) (1 : ZMod 2) -
        Finsupp.single (vertexEquivSimplexZero G w) 1) +
        (Finsupp.single (vertexEquivSimplexZero G w) 1 -
          Finsupp.single (vertexEquivSimplexZero G u) 1) =
        Finsupp.single (vertexEquivSimplexZero G v) 1 -
          Finsupp.single (vertexEquivSimplexZero G u) 1 := by
      simp only [sub_eq_add_neg, hneg_chain, add_assoc]
      rw [← add_assoc (Finsupp.single (vertexEquivSimplexZero G w) 1),
        ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
    rwa [heq] at hsum

private noncomputable def zmodTwoQuotBoundaryZeroEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ((graphComplex G).ZModTwoChain 0 ⧸
      LinearMap.range ((graphComplex G).zmodTwoBoundary 0)) ≃ₗ[ZMod 2]
      (G.ConnectedComponent → ZMod 2) := by
  classical
  let compSum : (graphComplex G).ZModTwoChain 0 →ₗ[ZMod 2] (G.ConnectedComponent → ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun σ ↦
      Pi.single (G.connectedComponentMk ((vertexEquivSimplexZero G).symm σ)) (1 : ZMod 2)
  have hker : LinearMap.range ((graphComplex G).zmodTwoBoundary 0) ≤ LinearMap.ker compSum := by
    rw [LinearMap.range_le_ker_iff]
    refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      zmodTwoBoundary_single, one_smul]
    rcases mem_graphComplex_iff.mp σ.2.1 with ⟨v, hv⟩ | ⟨u, v, hadj, huv_eq⟩
    · exfalso; have := σ.2.2; rw [hv, Finset.card_singleton] at this; omega
    · rw [zmodTwoBoundaryCell_edge G σ hadj.ne huv_eq, map_add]
      simp only [compSum, Finsupp.linearCombination_single, one_smul, Equiv.symm_apply_apply]
      rw [SimpleGraph.ConnectedComponent.sound hadj.reachable]
      ext C; simp [Pi.single_apply, CharTwo.add_self_eq_zero]
  let toF := Submodule.liftQ (LinearMap.range ((graphComplex G).zmodTwoBoundary 0)) compSum hker
  let rep : G.ConnectedComponent → V := fun C ↦ C.exists_rep.choose
  have hrep : ∀ C : G.ConnectedComponent, G.connectedComponentMk (rep C) = C :=
    fun C ↦ C.exists_rep.choose_spec
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on _ q (fun c hc ↦ ?_) hq
    rw [Submodule.Quotient.mk_eq_zero]
    have hcomp_zero : compSum c = 0 := hc
    have hc_eq : c = ∑ v : V, c (vertexEquivSimplexZero G v) •
        Finsupp.single (vertexEquivSimplexZero G v) (1 : ZMod 2) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      exact (Fintype.sum_equiv (vertexEquivSimplexZero G) _ _ fun v ↦ by simp).symm
    have hcomp_c : ∀ C : G.ConnectedComponent,
        compSum c C = ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.connectedComponentMk v = C),
          c (vertexEquivSimplexZero G v) := by
      intro C; conv_lhs => rw [hc_eq]
      simp only [compSum, map_sum, map_smul, Finsupp.linearCombination_single, one_smul,
        Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext v; simp [eq_comm]) fun _ _ ↦ rfl
    have hfib : (∑ C : G.ConnectedComponent, compSum c C •
        Finsupp.single (vertexEquivSimplexZero G (rep C)) (1 : ZMod 2)) =
        ∑ v : V, c (vertexEquivSimplexZero G v) •
          Finsupp.single
            (vertexEquivSimplexZero G (rep (G.connectedComponentMk v))) (1 : ZMod 2) := by
      simp_rw [hcomp_c, Finset.sum_filter, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ by simp
    have hzero_sum : (∑ C : G.ConnectedComponent, compSum c C •
        Finsupp.single (vertexEquivSimplexZero G (rep C)) (1 : ZMod 2)) = 0 := by
      simp [hcomp_zero]
    rw [hfib] at hzero_sum
    have hdiff : c = ∑ v : V, c (vertexEquivSimplexZero G v) •
        (Finsupp.single (vertexEquivSimplexZero G v) (1 : ZMod 2) -
          Finsupp.single (vertexEquivSimplexZero G (rep (G.connectedComponentMk v))) 1) := by
      rw [Finset.sum_congr rfl (fun v _ ↦ smul_sub _ _ _), Finset.sum_sub_distrib, hzero_sum,
        sub_zero, ← hc_eq]
    rw [hdiff]
    refine Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk v))
    exact single_sub_single_mem_range_of_walk G p
  · intro f
    refine ⟨Submodule.Quotient.mk (∑ C : G.ConnectedComponent,
      f C • Finsupp.single (vertexEquivSimplexZero G (rep C)) (1 : ZMod 2)), ?_⟩
    ext D
    change compSum (∑ C : G.ConnectedComponent,
      f C • Finsupp.single (vertexEquivSimplexZero G (rep C)) (1 : ZMod 2)) D = f D
    simp only [compSum, map_sum, map_smul, Finsupp.linearCombination_single, one_smul,
      Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single D]
    · rw [hrep D, Pi.single_eq_same, mul_one]
    · intro C _ hCD; rw [hrep C, Pi.single_eq_of_ne (Ne.symm hCD), mul_zero]
    · intro hD; exact (hD (Finset.mem_univ D)).elim

/-- Canonical `ZMod 2`-linear isomorphism between `H_0(graphComplex G; ZMod 2)` and functions
`G.ConnectedComponent → ZMod 2`. -/
noncomputable def zmodTwoHomologyZeroGraphComplexEquiv {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ((zmodTwoHomologyFunctor V 0).obj (graphComplex G)) ≃ₗ[ZMod 2]
      (G.ConnectedComponent → ZMod 2) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (hZeroEquiv (graphComplex G)).trans (zmodTwoQuotBoundaryZeroEquiv G)

/-- The `ZMod 2`-dimension of `H_0(graphComplex G; ZMod 2)` equals the number of connected
components of `G`. -/
theorem finrank_zmodTwoHomology_zero_graphComplex {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 0).obj (graphComplex G)) =
      Nat.card G.ConnectedComponent := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, (zmodTwoHomologyZeroGraphComplexEquiv G).finrank_eq,
    Module.finrank_pi]

private lemma mem_weightSublevel_graphComplex_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) (σ : Finset V) :
    σ ∈ (graphComplex G).weightSublevel hw 0 ↔ ∃ v, σ = {v} := by
  rw [mem_weightSublevel_iff, mem_graphComplex_iff]
  constructor
  · rintro ⟨⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩, hw0⟩
    · exact ⟨v, rfl⟩
    · exact (not_lt_of_ge hw0 (hw_edge u v hadj)).elim
  · rintro ⟨v, rfl⟩
    exact ⟨Or.inl ⟨v, rfl⟩, by rw [hw_vert v]⟩

private lemma isEmpty_simplex_one_weightSublevel_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    IsEmpty (((graphComplex G).weightSublevel hw 0).Simplex 1) := by
  refine ⟨fun σ ↦ ?_⟩
  rcases (mem_weightSublevel_graphComplex_zero G w hw hw_vert hw_edge σ.1).mp σ.2.1 with ⟨v, hv⟩
  have := σ.2.2; rw [hv, Finset.card_singleton] at this; omega

private lemma finrank_zmodTwoHomology_zero_weightSublevel_zero {V : Type*} [Finite V]
    [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor V 0).obj ((graphComplex G).weightSublevel hw 0)) =
      Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  let L0 := (graphComplex G).weightSublevel hw 0
  have h1 := isEmpty_simplex_one_weightSublevel_zero G w hw hw_vert hw_edge
  have : Subsingleton (L0.ZModTwoChain 1) := inferInstance
  have hb0 : L0.zmodTwoBoundary 0 = 0 :=
    LinearMap.ext fun x ↦ by rw [Subsingleton.elim x (0 : L0.ZModTwoChain 1), map_zero]; rfl
  have hrange : LinearMap.range (L0.zmodTwoBoundary 0) = ⊥ := by rw [hb0, LinearMap.range_zero]
  have : Fintype (L0.Simplex 0) :=
    Fintype.ofEquiv V (vertexEquivSublevelZero G hw hw_vert le_rfl)
  rw [Nat.card_eq_fintype_card, (hZeroEquiv L0).finrank_eq,
    (Submodule.quotEquivOfEqBot _ hrange).finrank_eq, finrank_zmodTwoChain L0 0,
    Fintype.card_congr (vertexEquivSublevelZero G hw hw_vert le_rfl)]

private lemma finrank_zmodTwoHomology_one_weightSublevel_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor V 1).obj ((graphComplex G).weightSublevel hw 0)) = 0 := by
  let L0 := (graphComplex G).weightSublevel hw 0
  have h1 := isEmpty_simplex_one_weightSublevel_zero G w hw hw_vert hw_edge
  have h2 : IsEmpty (L0.Simplex 2) :=
    ⟨fun σ ↦ (isEmpty_graphComplex_simplex_two G).elim
      (Simplex.mapOfLE ((graphComplex G).weightSublevel_le_self hw 0) σ)⟩
  have : Subsingleton (L0.ZModTwoChain 1) := inferInstance
  have : Subsingleton (LinearMap.ker (L0.zmodTwoBoundary 0)) := inferInstance
  rw [(hOneEquivOfIsEmptyTwo L0 h2).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

private lemma sum_antitone_sub_add_last {m : ℕ} (f : Fin (m + 1) → ℕ) (hf : Antitone f) :
    (∑ j : Fin m, (f j.castSucc - f j.succ)) + f (Fin.last m) = f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, add_assoc]
    have hstep : (f (Fin.last m).castSucc - f (Fin.last m).succ) + f (Fin.last (m + 1)) =
        f (Fin.last m).castSucc := by
      have hle : f (Fin.last m).succ ≤ f (Fin.last m).castSucc :=
        hf (Fin.castSucc_le_succ (Fin.last m))
      rw [← Fin.succ_last m]; omega
    rw [hstep]
    exact ih (fun i ↦ f i.castSucc) (fun i j hij ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hij))

/-- For any `a ≤ b`, the sublevel inclusion `(graphComplex G).weightSublevel hw a ≤
(graphComplex G).weightSublevel hw b` induces an injective map on degree-1 `ZMod 2`-homology. -/
theorem injective_zmodTwoHomology_one_weightSublevel {V : Type*} (G : SimpleGraph V)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w) {a b : ℝ} (hab : a ≤ b) :
    Function.Injective
      (((zmodTwoHomologyFunctor V 1).map
        (homOfLE ((graphComplex G).weightSublevel_mono hw hab))).hom) := by
  let L_a := (graphComplex G).weightSublevel hw a
  let L_b := (graphComplex G).weightSublevel hw b
  let h_ab := (graphComplex G).weightSublevel_mono hw hab
  let φ := zmodTwoChainComplexMap h_ab
  have hinj_chain : Function.Injective (zmodTwoChainMap h_ab 1) :=
    Finsupp.mapDomain_injective (Simplex.mapOfLE_injective h_ab)
  have : Mono (φ.f 1) := (ModuleCat.mono_iff_injective _).mpr hinj_chain
  have hd_zero : ∀ L : PreAbstractSimplicialComplex V, L ≤ graphComplex G →
      L.zmodTwoChainComplex.d 2 1 = 0 := by
    intro L hL
    have h2 : IsEmpty (L.Simplex 2) :=
      ⟨fun σ ↦ (isEmpty_graphComplex_simplex_two G).elim (Simplex.mapOfLE hL σ)⟩
    have : Subsingleton (L.ZModTwoChain 2) := inferInstance
    have hb1 : L.zmodTwoBoundary 1 = 0 := LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x (0 : L.ZModTwoChain 2), map_zero, LinearMap.zero_apply]
    change L.zmodTwoChainComplex.d (1 + 1) 1 = 0
    simp only [zmodTwoChainComplex_def, ChainComplex.of_d, hb1]; rfl
  have : IsIso (L_a.zmodTwoChainComplex.homologyπ 1) :=
    L_a.zmodTwoChainComplex.isIso_homologyπ 2 1 (by simp)
      (hd_zero L_a ((graphComplex G).weightSublevel_le_self hw a))
  have : IsIso (L_b.zmodTwoChainComplex.homologyπ 1) :=
    L_b.zmodTwoChainComplex.isIso_homologyπ 2 1 (by simp)
      (hd_zero L_b ((graphComplex G).weightSublevel_le_self hw b))
  have hmono_h : Mono (HomologicalComplex.homologyMap φ 1) := by
    have heq : HomologicalComplex.homologyMap φ 1 =
        inv (L_a.zmodTwoChainComplex.homologyπ 1) ≫
          HomologicalComplex.cyclesMap φ 1 ≫ L_b.zmodTwoChainComplex.homologyπ 1 := by
      rw [← HomologicalComplex.homologyπ_naturality φ 1, IsIso.inv_hom_id_assoc]
    rw [heq]; infer_instance
  exact (ModuleCat.mono_iff_injective _).mp hmono_h

/-- For `a ≤ b`, the degree-1 persistent Betti number of `(graphComplex G, w)` depends only on
the initial scale `a`. -/
theorem persistentSimplicialBetti_graphComplex_one {V : Type*} (G : SimpleGraph V)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w) {a b : ℝ} (hab : a ≤ b) :
    (graphComplex G).persistentSimplicialBetti hw 1 hab =
      Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor V 1).obj ((graphComplex G).weightSublevel hw a)) := by
  rw [persistentSimplicialBetti_def, CategoryTheory.persistentBetti_def,
    CategoryTheory.persistentSubmodule_def]
  have hinj := injective_zmodTwoHomology_one_weightSublevel G w hw hab
  change Function.Injective (((graphComplex G).persistentHomologyDiagram hw 1).map
    (homOfLE hab)).hom at hinj
  rw [LinearMap.range_eq_map, ← ((⊤ : Submodule (ZMod 2) _).equivMapOfInjective _ hinj).finrank_eq,
    finrank_top]
  rfl

private noncomputable def graphHomologyFinrank {V : Type*} (G : SimpleGraph V)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w) (k : ℕ) (a : ℝ) : ℕ :=
  Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj ((graphComplex G).weightSublevel hw a))

private noncomputable def edgeWeight {V : Type*} [DecidableEq V] (w : Finset V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ w {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩

private lemma graphComplex_threshold_grid {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (_ht : Monotone t),
      StrictMono t ∧ t 0 = 0 ∧ (∀ i : Fin (m + 1), 0 ≤ t i) ∧
      (∀ x, (x = 0 ∨ ∃ σ ∈ graphComplex G, w σ = x) ↔ x ∈ Set.range t) ∧
      Antitone (fun i ↦ graphHomologyFinrank G w hw 0 (t i)) ∧
      graphHomologyFinrank G w hw 0 (t 0) = Nat.card V ∧
      graphHomologyFinrank G w hw 0 (t (Fin.last m)) = Nat.card G.ConnectedComponent ∧
      Monotone (fun i ↦ graphHomologyFinrank G w hw 1 (t i)) ∧
      persistenceDiagram (graphComplex G) hK w hw 0 =
        (∑ j : Fin m, Multiset.replicate
          (graphHomologyFinrank G w hw 0 (t j.castSucc) -
            graphHomologyFinrank G w hw 0 (t j.succ)) (0, (t j.succ : WithTop ℝ))) +
          Multiset.replicate (Nat.card G.ConnectedComponent) (0, ⊤) ∧
      persistenceDiagram (graphComplex G) hK w hw 1 =
        ∑ j : Fin m, Multiset.replicate
          (graphHomologyFinrank G w hw 1 (t j.succ) -
            graphHomologyFinrank G w hw 1 (t j.castSucc)) (t j.succ, ⊤) := by
  classical
  have : Finite V := finite_of_graphComplex_faces_finite G hK
  let S := insert 0 (hK.toFinset.image w)
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  let m := S.card - 1
  have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
  let t : Fin (m + 1) → ℝ := S.orderEmbOfFin hcard
  have ht_smono : StrictMono t := (S.orderEmbOfFin hcard).strictMono
  have ht : Monotone t := ht_smono.monotone
  have ht0 : t 0 = 0 := by
    dsimp only [t]; rw [orderEmbOfFin_zero' hcard]
    refine le_antisymm (Finset.min'_le S 0 (Finset.mem_insert_self 0 _)) ?_
    refine Finset.le_min' S hS 0 fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hximg
    · exact le_rfl
    · rcases Finset.mem_image.mp hximg with ⟨σ, hσ, rfl⟩
      rcases mem_graphComplex_iff.mp (hK.mem_toFinset.mp hσ) with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
      · rw [hw_vert v]
      · exact (hw_edge u v hadj).le
  have ht_nonneg : ∀ i : Fin (m + 1), 0 ≤ t i := fun i ↦ ht0 ▸ ht (Fin.zero_le i)
  have hrange : ∀ x, (x = 0 ∨ ∃ σ ∈ graphComplex G, w σ = x) ↔ x ∈ Set.range t := by
    intro x; have hr := Finset.range_orderEmbOfFin S hcard
    change (x = 0 ∨ ∃ σ ∈ graphComplex G, w σ = x) ↔ x ∈ Set.range t
    rw [hr, Finset.mem_coe]
    simp only [S, Finset.mem_insert, Finset.mem_image, hK.mem_toFinset]; rfl
  have hsub_last : (graphComplex G).weightSublevel hw (t (Fin.last m)) = graphComplex G := by
    refine weightSublevel_eq_self hw fun σ hσ ↦ ?_
    have hwS : w σ ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (hK.mem_toFinset.mpr hσ))
    dsimp only [t]; rw [orderEmbOfFin_last' hcard]; exact Finset.le_max' S (w σ) hwS
  have hf₀_0 : graphHomologyFinrank G w hw 0 (t 0) = Nat.card V := by
    dsimp only [graphHomologyFinrank]; rw [ht0]
    exact finrank_zmodTwoHomology_zero_weightSublevel_zero G w hw hw_vert hw_edge
  have hf₀_last :
      graphHomologyFinrank G w hw 0 (t (Fin.last m)) = Nat.card G.ConnectedComponent := by
    dsimp only [graphHomologyFinrank]; rw [hsub_last]
    exact finrank_zmodTwoHomology_zero_graphComplex G
  have hf₁_0 : graphHomologyFinrank G w hw 1 (t 0) = 0 := by
    dsimp only [graphHomologyFinrank]; rw [ht0]
    exact finrank_zmodTwoHomology_one_weightSublevel_zero G w hw hw_vert hw_edge
  refine ⟨m, t, ht, ht_smono, ht0, ht_nonneg, hrange, ?_, hf₀_0, hf₀_last, ?_, ?_, ?_⟩
  · intro i j hij; dsimp only [graphHomologyFinrank]
    rw [← persistentSimplicialBetti_graphComplex_zero G w hw hw_vert
        (ht_nonneg 0) (ht (Fin.zero_le i)),
      ← persistentSimplicialBetti_graphComplex_zero G w hw hw_vert
        (ht_nonneg 0) (ht (Fin.zero_le j))]
    exact persistentSimplicialBetti_mono_right hK hw 0 (ht (Fin.zero_le i)) (ht hij)
  · intro i j hij; dsimp only [graphHomologyFinrank]
    rw [← persistentSimplicialBetti_graphComplex_one G w hw (ht hij),
      ← persistentSimplicialBetti_graphComplex_one G w hw (le_refl (t j))]
    exact persistentSimplicialBetti_mono_left hK hw 1 (ht hij) (le_refl (t j))
  · rw [persistenceDiagram_def, persistenceDiagramOnFinset_eq_gridDiagram _ w hw 0 _ hcard]
    change gridDiagram (graphComplex G) w hw 0 t ht = _
    rw [gridDiagram_def]; congr 1
    · rw [Fin.sum_univ_succ]
      have hrow0 : (∑ j : Fin (m + 1),
          if hij : (0 : Fin (m + 1)) < j then
            Multiset.replicate (gridFiniteMult (graphComplex G) w hw 0 t ht 0 j hij)
              (t 0, (t j : WithTop ℝ))
          else 0) =
          ∑ j : Fin m, Multiset.replicate
            (graphHomologyFinrank G w hw 0 (t j.castSucc) -
              graphHomologyFinrank G w hw 0 (t j.succ)) (0, (t j.succ : WithTop ℝ)) := by
        rw [Fin.sum_univ_succ]; simp only [lt_irrefl, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij
        · rw [gridFiniteMult_def]; dsimp only
          split_ifs with h0
          · simp at h0
          · have hj' : (⟨j.succ.val - 1,
                (Nat.sub_lt (Nat.zero_lt_of_lt hij) Nat.zero_lt_one).trans j.succ.isLt⟩ :
                Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
            have hb1 : (graphComplex G).persistentSimplicialBetti hw 0
                (ht (Fin.zero_le ⟨j.succ.val - 1,
                  (Nat.sub_lt (Nat.zero_lt_of_lt hij) Nat.zero_lt_one).trans j.succ.isLt⟩)) =
                graphHomologyFinrank G w hw 0 (t j.castSucc) := by
              rw [persistentSimplicialBetti_graphComplex_zero G w hw hw_vert (ht_nonneg 0)]
              exact congrArg (graphHomologyFinrank G w hw 0 ∘ t) hj'
            rw [hb1, persistentSimplicialBetti_graphComplex_zero G w hw hw_vert (ht_nonneg 0)
              (ht (Fin.succ_pos j).le), ht0]; rfl
        · exact (hij (Fin.succ_pos j)).elim
      have hrow_succ : (∑ i : Fin m, ∑ j : Fin (m + 1),
          if hij : i.succ < j then
            Multiset.replicate (gridFiniteMult (graphComplex G) w hw 0 t ht i.succ j hij)
              (t i.succ, (t j : WithTop ℝ))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · rw [gridFiniteMult_def]; dsimp only
          split_ifs with h0
          · rw [persistentSimplicialBetti_graphComplex_zero G w hw hw_vert (ht_nonneg i.succ) _,
              persistentSimplicialBetti_graphComplex_zero G w hw hw_vert (ht_nonneg i.succ) _,
              persistentSimplicialBetti_graphComplex_zero G w hw hw_vert
                (ht_nonneg ⟨i.succ.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.succ.isLt⟩) _,
              persistentSimplicialBetti_graphComplex_zero G w hw hw_vert
                (ht_nonneg ⟨i.succ.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.succ.isLt⟩) _,
              Nat.sub_self, Multiset.replicate_zero]
          · exact (h0 (Nat.succ_pos i.val)).elim
        · rfl
      rw [hrow0, hrow_succ, add_zero]
    · rw [Fin.sum_univ_succ]
      have h0 : Multiset.replicate (gridEssentialMult (graphComplex G) w hw 0 t ht 0)
          (t 0, (⊤ : WithTop ℝ)) =
          Multiset.replicate (Nat.card G.ConnectedComponent) (0, ⊤) := by
        rw [gridEssentialMult_def]; dsimp only
        split_ifs with h0
        · simp at h0
        · rw [persistentSimplicialBetti_graphComplex_zero G w hw hw_vert (ht_nonneg 0)
            (ht (Fin.le_last 0)), ht0]
          exact congrArg (fun n ↦ Multiset.replicate n (0, ⊤)) hf₀_last
      have hsucc : (∑ i : Fin m, Multiset.replicate
          (gridEssentialMult (graphComplex G) w hw 0 t ht i.succ)
          (t i.succ, (⊤ : WithTop ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [gridEssentialMult_def]; dsimp only
        split_ifs with h0
        · rw [persistentSimplicialBetti_graphComplex_zero G w hw hw_vert (ht_nonneg i.succ) _,
            persistentSimplicialBetti_graphComplex_zero G w hw hw_vert
              (ht_nonneg ⟨i.succ.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.succ.isLt⟩) _,
            Nat.sub_self, Multiset.replicate_zero]
        · exact (h0 (Nat.succ_pos i.val)).elim
      rw [h0, hsucc, add_zero]
  · rw [persistenceDiagram_def, persistenceDiagramOnFinset_eq_gridDiagram _ w hw 1 _ hcard]
    change gridDiagram (graphComplex G) w hw 1 t ht = _
    rw [gridDiagram_def]
    have hfin_zero : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i < j then
          Multiset.replicate (gridFiniteMult (graphComplex G) w hw 1 t ht i j hij)
            (t i, (t j : WithTop ℝ))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · rw [gridFiniteMult_def]; dsimp only
        rw [persistentSimplicialBetti_graphComplex_one G w hw _,
          persistentSimplicialBetti_graphComplex_one G w hw (ht hij.le), Nat.sub_self]
        split_ifs <;> simp
      · rfl
    rw [hfin_zero, zero_add, Fin.sum_univ_succ]
    have hess0 : Multiset.replicate
        (gridEssentialMult (graphComplex G) w hw 1 t ht 0) (t 0, (⊤ : WithTop ℝ)) = 0 := by
      rw [gridEssentialMult_def]; dsimp only
      split_ifs with h0
      · simp at h0
      · rw [persistentSimplicialBetti_graphComplex_one G w hw (ht (Fin.le_last 0))]
        change Multiset.replicate (graphHomologyFinrank G w hw 1 (t 0)) (t 0, (⊤ : WithTop ℝ)) = 0
        rw [hf₁_0, Multiset.replicate_zero]
    rw [hess0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gridEssentialMult_def]; dsimp only
    split_ifs with h0
    · have hj' : (⟨j.succ.val - 1,
          (Nat.sub_lt h0 Nat.zero_lt_one).trans j.succ.isLt⟩ : Fin (m + 1)) =
          j.castSucc := Fin.ext (by simp)
      have hb_eq : (graphComplex G).persistentSimplicialBetti hw 1
          (ht (Fin.le_last ⟨j.succ.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans j.succ.isLt⟩)) =
          (graphComplex G).persistentSimplicialBetti hw 1 (ht (Fin.le_last j.castSucc)) :=
        betti_congr_endpoints (graphComplex G) hw 1 _ _ (congrArg t hj') rfl
      rw [hb_eq, persistentSimplicialBetti_graphComplex_one G w hw (ht (Fin.le_last j.succ)),
        persistentSimplicialBetti_graphComplex_one G w hw (ht (Fin.le_last j.castSucc))]; rfl
    · exact (h0 (Nat.succ_pos j.val)).elim

/-- Every point in the degree-0 persistence diagram of `(graphComplex G, w)` is born at `0`. -/
theorem fst_eq_zero_of_mem_persistenceDiagram_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v})
    {p : ℝ × WithTop ℝ} (hp : p ∈ persistenceDiagram (graphComplex G) hK w hw 0) :
    p.1 = 0 := by
  obtain ⟨m, t, _, _, _, _, _, _, _, _, _, hdiag0, _⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  rw [hdiag0, Multiset.mem_add] at hp
  rcases hp with hp_fin | hp_ess
  · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hp_fin
    exact congrArg Prod.fst (Multiset.mem_replicate.mp hj).2
  · exact congrArg Prod.fst (Multiset.mem_replicate.mp hp_ess).2

/-- The total number of points (counted with multiplicity) in the degree-0 persistence diagram of
`(graphComplex G, w)` equals the number of vertices `Nat.card V`. -/
theorem card_persistenceDiagram_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    (persistenceDiagram (graphComplex G) hK w hw 0).card = Nat.card V := by
  obtain ⟨m, t, _, _, _, _, _, hf₀_anti, hf₀_0, hf₀_last, _, hdiag0, _⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  rw [hdiag0, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
  simp_rw [Multiset.card_replicate]
  rw [← hf₀_last, sum_antitone_sub_add_last _ hf₀_anti, hf₀_0]

/-- The multiplicity of `(0, ⊤)` in the degree-0 persistence diagram of `(graphComplex G, w)`
equals the number of connected components `Nat.card G.ConnectedComponent`. -/
theorem count_top_persistenceDiagram_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    Multiset.count (0, ⊤) (persistenceDiagram (graphComplex G) hK w hw 0) =
      Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨m, t, _, _, _, _, _, _, _, _, _, hdiag0, _⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  rw [hdiag0, Multiset.count_add, multiset_count_finset_sum, Multiset.count_replicate_self]
  trans 0 + Nat.card G.ConnectedComponent
  · congr 1
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right]
    intro h; exact WithTop.coe_ne_top (Prod.mk.inj h).2
  · exact zero_add _

/-- The number of non-essential (finite-death) points in the degree-0 persistence diagram of
`(graphComplex G, w)` equals `Nat.card V - Nat.card G.ConnectedComponent`. -/
theorem card_filter_ne_top_persistenceDiagram_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    ((persistenceDiagram (graphComplex G) hK w hw 0).filter (fun p ↦ p.2 ≠ ⊤)).card =
      Nat.card V - Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨m, t, _, _, _, _, _, hf₀_anti, hf₀_0, hf₀_last, _, hdiag0, _⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  rw [hdiag0, Multiset.filter_add, Multiset.card_add]
  have hfilt_ess : (Multiset.replicate (Nat.card G.ConnectedComponent) (0, ⊤)).filter
      (fun p : ℝ × WithTop ℝ ↦ p.2 ≠ ⊤) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp; rw [(Multiset.mem_replicate.mp hp).2]; simp
  have hfilt_fin : ((∑ j : Fin m,
      Multiset.replicate (graphHomologyFinrank G w hw 0 (t j.castSucc) -
        graphHomologyFinrank G w hw 0 (t j.succ)) (0, (t j.succ : WithTop ℝ))).filter
      (fun p : ℝ × WithTop ℝ ↦ p.2 ≠ ⊤)) =
      ∑ j : Fin m, Multiset.replicate (graphHomologyFinrank G w hw 0 (t j.castSucc) -
        graphHomologyFinrank G w hw 0 (t j.succ)) (0, (t j.succ : WithTop ℝ)) := by
    rw [multiset_filter_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.filter_eq_self]
    intro p hp; rw [(Multiset.mem_replicate.mp hp).2]; exact WithTop.coe_ne_top
  rw [hfilt_ess, Multiset.card_zero, add_zero, hfilt_fin, Multiset.card_sum]
  simp_rw [Multiset.card_replicate]
  have htele := sum_antitone_sub_add_last _ hf₀_anti
  rw [hf₀_0, hf₀_last] at htele
  omega

/-- Every point in the degree-1 persistence diagram of `(graphComplex G, w)` is essential
(`p.2 = ⊤`) and has strictly positive birth time (`0 < p.1`). -/
theorem snd_eq_top_and_fst_pos_of_mem_persistenceDiagram_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v})
    {p : ℝ × WithTop ℝ} (hp : p ∈ persistenceDiagram (graphComplex G) hK w hw 1) :
    p.2 = ⊤ ∧ 0 < p.1 := by
  obtain ⟨m, t, _, ht_smono, ht0, _, _, _, _, _, _, _, hdiag1⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  rw [hdiag1] at hp
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hj).2]
  exact ⟨rfl, ht0 ▸ ht_smono (Fin.succ_pos j)⟩

private lemma exists_adj_of_simplex_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (σ : (graphComplex G).Simplex 1) :
    ∃ u v, G.Adj u v ∧ σ.1 = {u, v} := by
  rcases mem_graphComplex_iff.mp σ.2.1 with ⟨v, hv⟩ | h
  · exfalso; have := σ.2.2; rw [hv, Finset.card_singleton] at this; omega
  · exact h

private lemma sym2_eq_of_pair_eq {V : Type*} [DecidableEq V] {u₁ v₁ u₂ v₂ : V}
    (h1 : u₁ ≠ v₁) (h : ({u₁, v₁} : Finset V) = {u₂, v₂}) :
    s(u₁, v₁) = s(u₂, v₂) := by
  have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := h ▸ Finset.mem_insert_self u₁ {v₁}
  have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
  rcases Finset.mem_insert.mp hu₁ with rfl | hu₁' <;>
    rcases Finset.mem_insert.mp hv₁ with hv₁' | hv₁'
  · exact (h1 hv₁'.symm).elim
  · rw [Finset.mem_singleton.mp hv₁']
  · rw [Finset.mem_singleton.mp hu₁', hv₁', Sym2.eq_swap]
  · exact (h1 ((Finset.mem_singleton.mp hu₁').trans (Finset.mem_singleton.mp hv₁').symm)).elim

private noncomputable def edgeFinsetEquivSimplexOne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset ≃ (graphComplex G).Simplex 1 where
  toFun e :=
    ⟨Sym2.lift ⟨fun u v ↦ ({u, v} : Finset V), fun u v ↦ Finset.pair_comm u v⟩ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        exact ⟨mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩), Finset.card_pair hadj.ne⟩⟩
  invFun σ :=
    let h := exists_adj_of_simplex_one G σ
    ⟨s(h.choose, h.choose_spec.choose),
      SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h.choose_spec.choose_spec.1)⟩
  left_inv e := by
    dsimp only; rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      apply Subtype.ext; dsimp only
      have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      let σ : (graphComplex G).Simplex 1 :=
        ⟨{u, v}, mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩), Finset.card_pair hadj.ne⟩
      exact (sym2_eq_of_pair_eq hadj.ne
        (exists_adj_of_simplex_one G σ).choose_spec.choose_spec.2).symm
  right_inv σ := by
    dsimp only
    exact Subtype.ext (exists_adj_of_simplex_one G σ).choose_spec.choose_spec.2.symm

private noncomputable def edgeFilterEquivSublevelOne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {w : Finset V → ℝ}
    (hw : (graphComplex G).IsFaceMonotone w) (a : ℝ) :
    {e ∈ G.edgeFinset | edgeWeight w e ≤ a} ≃ ((graphComplex G).weightSublevel hw a).Simplex 1 where
  toFun e :=
    let τ := edgeFinsetEquivSimplexOne G ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    ⟨τ.1, ⟨τ.2.1, by
      have hle := (Finset.mem_filter.mp e.2).2
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v => exact hle⟩, τ.2.2⟩
  invFun σ :=
    let τ : (graphComplex G).Simplex 1 :=
      Simplex.mapOfLE ((graphComplex G).weightSublevel_le_self hw a) σ
    let e := (edgeFinsetEquivSimplexOne G).symm τ
    ⟨e.1, Finset.mem_filter.mpr ⟨e.2, by
      have hτ : (edgeFinsetEquivSimplexOne G e).1 = σ.1 :=
        congrArg Subtype.val ((edgeFinsetEquivSimplexOne G).apply_symm_apply τ)
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        change w {u, v} ≤ a
        have huv : ({u, v} : Finset V) = σ.1 := hτ
        rw [huv]; exact σ.2.1.2⟩⟩
  left_inv e := by
    dsimp only
    let τ := edgeFinsetEquivSimplexOne G ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    have hτ : Simplex.mapOfLE ((graphComplex G).weightSublevel_le_self hw a)
        ⟨τ.1, ⟨τ.2.1, by
          have hle := (Finset.mem_filter.mp e.2).2
          rcases e with ⟨e, he⟩
          induction e using Sym2.inductionOn with
          | _ u v => exact hle⟩, τ.2.2⟩ = τ := Subtype.ext rfl
    apply Subtype.ext
    change ((edgeFinsetEquivSimplexOne G).symm _).1 = e.1
    rw [hτ, Equiv.symm_apply_apply]
  right_inv σ := by
    dsimp only
    let τ : (graphComplex G).Simplex 1 :=
      Simplex.mapOfLE ((graphComplex G).weightSublevel_le_self hw a) σ
    let e := (edgeFinsetEquivSimplexOne G).symm τ
    have he_eta : (⟨e.1, e.2⟩ : G.edgeFinset) = e := Subtype.ext rfl
    apply Subtype.ext
    change (edgeFinsetEquivSimplexOne G ⟨e.1, e.2⟩).1 = σ.1
    rw [he_eta]
    exact congrArg Subtype.val ((edgeFinsetEquivSimplexOne G).apply_symm_apply τ)

private lemma euler_poincare_weightSublevel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    graphHomologyFinrank G w hw 0 a +
      (G.edgeFinset.filter (fun e ↦ edgeWeight w e ≤ a)).card =
    Fintype.card V + graphHomologyFinrank G w hw 1 a := by
  let L := (graphComplex G).weightSublevel hw a
  have h2 : IsEmpty (L.Simplex 2) :=
    ⟨fun σ ↦ (isEmpty_graphComplex_simplex_two G).elim
      (Simplex.mapOfLE ((graphComplex G).weightSublevel_le_self hw a) σ)⟩
  have : Fintype (L.Simplex 0) := Fintype.ofEquiv V (vertexEquivSublevelZero G hw hw_vert ha)
  have : Fintype (L.Simplex 1) := Fintype.ofEquiv _ (edgeFilterEquivSublevelOne G hw a)
  have hep := euler_poincare_one_dim L h2
  rw [Fintype.card_congr (vertexEquivSublevelZero G hw hw_vert ha).symm,
    Fintype.card_congr (edgeFilterEquivSublevelOne G hw a).symm, Fintype.card_coe] at hep
  exact hep

/-- For every `d > 0`, the total multiplicity of `(0, d)` in degree-0 persistence and `(d, ⊤)` in
degree-1 persistence equals the number of edges of `G` with weight `d`. -/
theorem count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset {V : Type*}
    [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) {d : ℝ} (hd : 0 < d) :
    Multiset.count (0, (d : WithTop ℝ)) (persistenceDiagram (graphComplex G) hK w hw 0) +
      Multiset.count (d, ⊤) (persistenceDiagram (graphComplex G) hK w hw 1) =
    (G.edgeFinset.filter (fun e ↦
      Sym2.lift ⟨fun u v ↦ w {u, v},
        fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e = d)).card := by
  classical
  have : Finite V := finite_of_graphComplex_faces_finite G hK
  have : Fintype V := Fintype.ofFinite V
  change _ + _ = (G.edgeFinset.filter (fun e ↦ edgeWeight w e = d)).card
  obtain ⟨m, t, _, ht_smono, ht0, _, hrange, hf₀_anti, _, _, hf₁_mono, hdiag0, hdiag1⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  by_cases hd_mem : d ∈ Set.range t
  · obtain ⟨r, rfl⟩ := hd_mem
    have hr_pos : 0 < r.val := by
      by_contra hr0
      have hr_eq : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hr_eq; rw [ht0] at hd; exact lt_irrefl 0 hd
    let j : Fin m := ⟨r.val - 1, by omega⟩
    have hj_succ : j.succ = r := Fin.ext (by simp [j]; omega)
    rw [← hj_succ]
    have hc0 : Multiset.count (0, (t j.succ : WithTop ℝ))
        (persistenceDiagram (graphComplex G) hK w hw 0) =
        graphHomologyFinrank G w hw 0 (t j.castSucc) -
          graphHomologyFinrank G w hw 0 (t j.succ) := by
      rw [hdiag0, Multiset.count_add, multiset_count_finset_sum, Multiset.count_replicate,
        ite_eq_right (fun h ↦ WithTop.top_ne_coe (Prod.mk.inj h).2), add_zero]
      rw [Finset.sum_eq_single j]
      · rw [Multiset.count_replicate_self]
      · intro k _ hkj
        rw [Multiset.count_replicate, ite_eq_right]
        intro h
        exact (hkj (Fin.succ_inj.mp
          (ht_smono.injective (WithTop.coe_inj.mp (Prod.mk.inj h).2)))).elim
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hc1 : Multiset.count (t j.succ, ⊤)
        (persistenceDiagram (graphComplex G) hK w hw 1) =
        graphHomologyFinrank G w hw 1 (t j.succ) -
          graphHomologyFinrank G w hw 1 (t j.castSucc) := by
      rw [hdiag1, multiset_count_finset_sum, Finset.sum_eq_single j]
      · rw [Multiset.count_replicate_self]
      · intro k _ hkj
        rw [Multiset.count_replicate, ite_eq_right]
        intro h; exact (hkj (Fin.succ_inj.mp (ht_smono.injective (Prod.mk.inj h).1))).elim
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hc0, hc1]
    have hep1 :=
      euler_poincare_weightSublevel G w hw hw_vert
        (ht0 ▸ ht_smono.monotone (Fin.zero_le j.castSucc))
    have hep2 :=
      euler_poincare_weightSublevel G w hw hw_vert
        (ht0 ▸ ht_smono.monotone (Fin.zero_le j.succ))
    have hf₀_le : graphHomologyFinrank G w hw 0 (t j.succ) ≤
        graphHomologyFinrank G w hw 0 (t j.castSucc) := hf₀_anti (Fin.castSucc_le_succ j)
    have hf₁_le : graphHomologyFinrank G w hw 1 (t j.castSucc) ≤
        graphHomologyFinrank G w hw 1 (t j.succ) := hf₁_mono (Fin.castSucc_le_succ j)
    have hsplit : (G.edgeFinset.filter (fun e ↦ edgeWeight w e ≤ t j.succ)).card =
        (G.edgeFinset.filter (fun e ↦ edgeWeight w e ≤ t j.castSucc)).card +
          (G.edgeFinset.filter (fun e ↦ edgeWeight w e = t j.succ)).card := by
      have hunion : G.edgeFinset.filter (fun e ↦ edgeWeight w e ≤ t j.succ) =
          G.edgeFinset.filter (fun e ↦ edgeWeight w e ≤ t j.castSucc) ∪
            G.edgeFinset.filter (fun e ↦ edgeWeight w e = t j.succ) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨he, hle⟩ ↦ ?_, ?_⟩
        · by_cases hle' : edgeWeight w e ≤ t j.castSucc
          · exact Or.inl ⟨he, hle'⟩
          · refine Or.inr ⟨he, ?_⟩
            have hew_mem : edgeWeight w e ∈ Set.range t := by
              rw [← hrange (edgeWeight w e)]; right
              induction e using Sym2.inductionOn with
              | _ u v =>
                have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
                exact ⟨{u, v}, mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩), rfl⟩
            obtain ⟨q, hq⟩ := hew_mem
            rw [← hq] at hle hle' ⊢
            have h1 := Fin.lt_def.mp (ht_smono.lt_iff_lt.mp (lt_of_not_ge hle'))
            have h2 := Fin.le_iff_val_le_val.mp (ht_smono.le_iff_le.mp hle)
            simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
            exact congrArg t (Fin.ext (by
              rw [Fin.val_succ]
              exact Nat.le_antisymm h2 h1))
        · rintro (⟨he, hle'⟩ | ⟨he, heq⟩)
          · exact ⟨he, hle'.trans (ht_smono.monotone (Fin.castSucc_le_succ j))⟩
          · exact ⟨he, heq.le⟩
      have hdisj : Disjoint
          (G.edgeFinset.filter (fun e ↦ edgeWeight w e ≤ t j.castSucc))
          (G.edgeFinset.filter (fun e ↦ edgeWeight w e = t j.succ)) :=
        Finset.disjoint_filter.mpr fun e _ hle heq ↦
          not_lt_of_ge hle (heq ▸ ht_smono (Fin.castSucc_lt_succ (i := j)))
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  · have hc0 : Multiset.count (0, (d : WithTop ℝ))
        (persistenceDiagram (graphComplex G) hK w hw 0) = 0 := by
      rw [hdiag0, Multiset.count_add, multiset_count_finset_sum, Multiset.count_replicate,
        ite_eq_right (fun h ↦ WithTop.top_ne_coe (Prod.mk.inj h).2), add_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Multiset.count_replicate, ite_eq_right]
      intro h; exact (hd_mem ⟨j.succ, WithTop.coe_inj.mp (Prod.mk.inj h).2⟩).elim
    have hc1 : Multiset.count (d, ⊤)
        (persistenceDiagram (graphComplex G) hK w hw 1) = 0 := by
      rw [hdiag1, multiset_count_finset_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Multiset.count_replicate, ite_eq_right]
      intro h; exact (hd_mem ⟨j.succ, (Prod.mk.inj h).1⟩).elim
    have hfilt : G.edgeFinset.filter (fun e ↦ edgeWeight w e = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he h_eq
      apply hd_mem; rw [← hrange d]; right
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        exact ⟨{u, v}, mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩), h_eq⟩
    rw [hc0, hc1, add_zero, hfilt, Finset.card_empty]

private lemma count_edgeWeights_eq_card_filter {U : Type*} [DecidableEq U]
    (F : SimpleGraph U) [Fintype F.edgeSet] (wF : Finset U → ℝ) (d : ℝ) :
    Multiset.count d (F.edgeFinset.val.map
        (Sym2.lift ⟨fun u v ↦ wF {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩)) =
      (F.edgeFinset.filter (fun e ↦
        Sym2.lift ⟨fun u v ↦ wF {u, v},
          fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e = d)).card := by
  classical
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

private lemma count_edgeWeights_eq_zero_of_nonpos {U : Type*} [DecidableEq U]
    (F : SimpleGraph U) [Fintype F.edgeSet] (wF : Finset U → ℝ)
    (hwF_edge : ∀ u v, F.Adj u v → 0 < wF {u, v}) {d : ℝ} (hd : ¬ 0 < d) :
    Multiset.count d (F.edgeFinset.val.map
        (Sym2.lift ⟨fun u v ↦ wF {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩)) = 0 := by
  classical
  rw [Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨e, he, rfl⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : F.Adj u v := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
    exact hd (hwF_edge u v hadj)

/-- **Edge-Weight Multiset Reconstruction Theorem**: if two finite edge-weighted graphs `(G, wG)`
and `(H, wH)` (with zero vertex weights and strictly positive edge weights) have identical degree-0
and degree-1 persistence diagrams, then `G` and `H` have the exact same multiset of edge weights. -/
theorem edgeWeights_multiset_eq_of_persistenceDiagram_eq {V W : Type*}
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) [Fintype H.edgeSet]
    (hKG : (graphComplex G).faces.Finite) (hKH : (graphComplex H).faces.Finite)
    (wG : Finset V → ℝ) (hwG : (graphComplex G).IsFaceMonotone wG)
    (hwG_vert : ∀ v, wG {v} = 0) (hwG_edge : ∀ u v, G.Adj u v → 0 < wG {u, v})
    (wH : Finset W → ℝ) (hwH : (graphComplex H).IsFaceMonotone wH)
    (hwH_vert : ∀ v, wH {v} = 0) (hwH_edge : ∀ u v, H.Adj u v → 0 < wH {u, v})
    (h_diag :
      (persistenceDiagram (graphComplex G) hKG wG hwG 0,
        persistenceDiagram (graphComplex G) hKG wG hwG 1) =
      (persistenceDiagram (graphComplex H) hKH wH hwH 0,
        persistenceDiagram (graphComplex H) hKH wH hwH 1)) :
    G.edgeFinset.val.map
        (Sym2.lift ⟨fun u v ↦ wG {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩) =
      H.edgeFinset.val.map
        (Sym2.lift ⟨fun u v ↦ wH {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩) := by
  classical
  ext d
  by_cases hd : 0 < d
  · rw [count_edgeWeights_eq_card_filter G wG d, count_edgeWeights_eq_card_filter H wH d,
      ← count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset
        G hKG wG hwG hwG_vert hwG_edge hd,
      ← count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset
        H hKH wH hwH hwH_vert hwH_edge hd]
    rcases Prod.mk.inj h_diag with ⟨h0, h1⟩
    rw [h0, h1]
  · rw [count_edgeWeights_eq_zero_of_nonpos G wG hwG_edge hd,
      count_edgeWeights_eq_zero_of_nonpos H wH hwH_edge hd]

/-- Every point `p` in the degree-0 persistence diagram of `(graphComplex G, w)` is either
`(0, ⊤)` or `(0, w {u, v})` for some edge `G.Adj u v`. -/
theorem mem_persistenceDiagram_zero_eq_top_or_edge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v})
    {p : ℝ × WithTop ℝ} (hp : p ∈ persistenceDiagram (graphComplex G) hK w hw 0) :
    p = (0, ⊤) ∨ ∃ u v : V, G.Adj u v ∧ p = (0, (w {u, v} : WithTop ℝ)) := by
  classical
  have : Finite V := finite_of_graphComplex_faces_finite G hK
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨m, t, _, ht_smono, ht0, _, _, _, _, _, _, hdiag0, _⟩ :=
    graphComplex_threshold_grid G hK w hw hw_vert hw_edge
  have hp' := hp
  rw [hdiag0, Multiset.mem_add] at hp'
  rcases hp' with hp_fin | hp_ess
  · right
    obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hp_fin
    have hp_eq : p = (0, (t j.succ : WithTop ℝ)) := (Multiset.mem_replicate.mp hj).2
    have hd_pos : 0 < t j.succ := ht0 ▸ ht_smono (Fin.succ_pos j)
    have hcnt_pos : 0 < Multiset.count (0, (t j.succ : WithTop ℝ))
        (persistenceDiagram (graphComplex G) hK w hw 0) :=
      Multiset.count_pos.mpr (hp_eq ▸ hp)
    have hsum := count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset
      G hK w hw hw_vert hw_edge hd_pos
    have hfilt_pos : 0 < (G.edgeFinset.filter (fun e ↦
        Sym2.lift ⟨fun u v ↦ w {u, v},
          fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e = t j.succ)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hfilt_pos
    rcases Finset.mem_filter.mp he with ⟨heG, hew⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact ⟨u, v, G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG), by rw [hp_eq, ← hew]; rfl⟩
  · left
    exact (Multiset.mem_replicate.mp hp_ess).2

/-- Every point `p` in the degree-1 persistence diagram of `(graphComplex G, w)` has the form
`(w {u, v}, ⊤)` for some edge `G.Adj u v`. -/
theorem mem_persistenceDiagram_one_eq_edge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v})
    {p : ℝ × WithTop ℝ} (hp : p ∈ persistenceDiagram (graphComplex G) hK w hw 1) :
    ∃ u v : V, G.Adj u v ∧ p = (w {u, v}, ⊤) := by
  classical
  have : Finite V := finite_of_graphComplex_faces_finite G hK
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨hp2, hp1⟩ := snd_eq_top_and_fst_pos_of_mem_persistenceDiagram_one
    G hK w hw hw_vert hw_edge hp
  have hp_eq : p = (p.1, ⊤) := Prod.ext rfl hp2
  have hcnt_pos : 0 < Multiset.count (p.1, ⊤)
      (persistenceDiagram (graphComplex G) hK w hw 1) :=
    Multiset.count_pos.mpr (hp_eq ▸ hp)
  have hsum := count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset
    G hK w hw hw_vert hw_edge hp1
  have hfilt_pos : 0 < (G.edgeFinset.filter (fun e ↦
      Sym2.lift ⟨fun u v ↦ w {u, v},
        fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e = p.1)).card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hfilt_pos
  rcases Finset.mem_filter.mp he with ⟨heG, hew⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact ⟨u, v, G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG), by rw [hp_eq, ← hew]; rfl⟩

/-- The cardinality of the degree-1 persistence diagram of `(graphComplex G, w)` is bounded above
by the number of edges `G.edgeFinset.card`. -/
theorem card_persistenceDiagram_one_le_edgeFinset_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hK : (graphComplex G).faces.Finite)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) (hw_edge : ∀ u v, G.Adj u v → 0 < w {u, v}) :
    (persistenceDiagram (graphComplex G) hK w hw 1).card ≤ G.edgeFinset.card := by
  classical
  let pd1 := persistenceDiagram (graphComplex G) hK w hw 1
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ w {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩
  let D : Finset ℝ := G.edgeFinset.image f
  have hcard_pd1 : pd1.card = ∑ d ∈ D, Multiset.count (d, (⊤ : WithTop ℝ)) pd1 := by
    rw [← Multiset.toFinset_sum_count_eq pd1]
    have hsub : pd1.toFinset ⊆ D.image (fun d : ℝ ↦ (d, (⊤ : WithTop ℝ))) := by
      intro p hp
      obtain ⟨u, v, hadj, rfl⟩ := mem_persistenceDiagram_one_eq_edge G hK w hw hw_vert hw_edge
        (Multiset.mem_toFinset.mp hp)
      exact Finset.mem_image.mpr ⟨w {u, v},
        Finset.mem_image.mpr
          ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), rfl⟩,
        rfl⟩
    rw [Finset.sum_subset hsub (fun p _ hp ↦ Multiset.count_eq_zero.mpr
      (mt Multiset.mem_toFinset.mpr hp)),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  rw [hcard_pd1]
  have hle_sum : ∑ d ∈ D, Multiset.count (d, (⊤ : WithTop ℝ)) pd1 ≤
      ∑ d ∈ D, (G.edgeFinset.filter (fun e ↦ f e = d)).card := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp hd
    have hpos : 0 < f e := by
      induction e using Sym2.inductionOn with
      | _ u v => exact hw_edge u v (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG))
    have hsum := count_persistenceDiagram_zero_add_one_eq_card_filter_edgeFinset
      G hK w hw hw_vert hw_edge hpos
    exact Nat.le_of_add_left_le (le_of_eq hsum)
  refine hle_sum.trans (le_of_eq ?_)
  exact (Finset.card_eq_sum_card_fiberwise fun e he ↦ Finset.mem_image_of_mem f he).symm

end GraphPersistence

end Papers.arxiv_2412_17468
