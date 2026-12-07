module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.AllEven
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.HomDistinguishing
import PaperLib.Combinatorics.GraphMinor.BoundedDepthTreewidth
import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber
import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.CFIHomomorphism
import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.Monotonicity
import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.OddomorphismPullback
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card

/-!
# Weisfeiler-Leman Dimension Definitions and Bounded-Treewidth Closure

This module sets up the Section 6 definitions of Curticapean and Neuen (`arXiv:2407.07051v3`):

* Unlabeled finite simple graphs `FiniteUnlabeledGraph`, lifted homomorphism counts
  `unlabeledHomCount`, treewidth `unlabeledTreewidth`, and edge count `unlabeledEdgeCount`.
* Independent-set partitions `IsIndepPartition`, quotient graphs `quotientGraph`, and the
  quotient relation `IsQuotient` (`F ⪯ H`).
* Dvořák's homomorphism-count characterization of `k`-WL (`IsWLDetermined`) and the
  Weisfeiler-Leman dimension `wlDim`.
* **Homomorphism-distinguishing closure of bounded treewidth**
  (`isHomDistinguishingClosed_hasTreewidthLe`), proved unconditionally under standard Lean axioms
  via bounded-depth treewidth and Cai–Fürer–Immerman oddomorphism pullbacks.
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph
open scoped BigOperators

/-! ### Unlabeled Finite Graphs, Independent-Set Quotients, and WL Dimension -/

section Definitions

/-- The type of finite unlabeled simple graphs (pairs of vertex count `n` and an isomorphism class
of graphs on `Fin n`). Two elements are equal iff their representatives are isomorphic. -/
abbrev FiniteUnlabeledGraph : Type := Σ n : ℕ, UnlabeledGraph n

/-- Construct a `FiniteUnlabeledGraph` from a labeled `k`-vertex graph. -/
@[expose] def toFiniteUnlabeled {k : ℕ} (F : SimpleGraph (Fin k)) : FiniteUnlabeledGraph :=
  ⟨k, Quotient.mk (isoSetoid k) F⟩

theorem toFiniteUnlabeled_fst {k : ℕ} (F : SimpleGraph (Fin k)) :
    (toFiniteUnlabeled F).1 = k := by
  rfl

theorem toFiniteUnlabeled_snd {k : ℕ} (F : SimpleGraph (Fin k)) :
    (toFiniteUnlabeled F).2 = Quotient.mk (isoSetoid k) F := by
  rfl

theorem toFiniteUnlabeled_eq_iff {k m : ℕ} {F : SimpleGraph (Fin k)} {G : SimpleGraph (Fin m)} :
    toFiniteUnlabeled F = toFiniteUnlabeled G ↔ Nonempty (F ≃g G) := by
  constructor
  · intro h
    have hkm : k = m := congrArg Sigma.fst h
    subst hkm
    exact isoSetoid_mk_eq_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨e⟩
    have hkm : k = m := by simpa using Fintype.card_congr e.toEquiv
    subst hkm
    exact Sigma.ext rfl (heq_of_eq (isoSetoid_mk_eq_iff.mpr ⟨e⟩))

/-- Homomorphism count `#Hom(F → G)` lifted to `FiniteUnlabeledGraph`. -/
noncomputable def unlabeledHomCount (U : FiniteUnlabeledGraph) {V : Type*} (G : SimpleGraph V) :
    ℕ :=
  Quotient.liftOn U.2 (fun F => Nat.card (F →g G)) fun _ _ h => by
    obtain ⟨e⟩ := isoSetoid_mk_eq_iff.mp (Quotient.sound h)
    exact e.card_hom_left_eq

@[simp] theorem unlabeledHomCount_toFiniteUnlabeled {k : ℕ} (F : SimpleGraph (Fin k))
    {V : Type*} (G : SimpleGraph V) :
    unlabeledHomCount (toFiniteUnlabeled F) G = Nat.card (F →g G) := by
  rfl

/-- Treewidth lifted to `FiniteUnlabeledGraph`. -/
noncomputable def unlabeledTreewidth (U : FiniteUnlabeledGraph) : ℕ :=
  Quotient.liftOn U.2 (fun F => F.treewidth) fun _ _ h => by
    obtain ⟨e⟩ := isoSetoid_mk_eq_iff.mp (Quotient.sound h)
    exact e.treewidth_eq

@[simp] theorem unlabeledTreewidth_toFiniteUnlabeled {k : ℕ} (F : SimpleGraph (Fin k)) :
    unlabeledTreewidth (toFiniteUnlabeled F) = F.treewidth := by
  rfl

/-- Edge count lifted to `FiniteUnlabeledGraph`. -/
noncomputable def unlabeledEdgeCount (U : FiniteUnlabeledGraph) : ℕ :=
  Quotient.liftOn U.2 (fun F => F.edgeSet.ncard) fun F₁ F₂ h => by
    classical
    obtain ⟨e⟩ := isoSetoid_mk_eq_iff.mp (Quotient.sound h)
    rw [← SimpleGraph.coe_edgeFinset F₁, ← SimpleGraph.coe_edgeFinset F₂,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun a _ => Sym2.map e a) ?_ ?_ ?_
    · intro a ha
      induction a using Sym2.ind with
      | _ u v =>
        exact SimpleGraph.mem_edgeFinset.mpr (e.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp ha))
    · intro a₁ _ a₂ _ hEq
      exact Sym2.map.injective e.injective hEq
    · intro b hb
      induction b using Sym2.ind with
      | _ u v =>
        refine ⟨s(e.symm u, e.symm v), SimpleGraph.mem_edgeFinset.mpr ?_, by simp [Sym2.map_mk]⟩
        exact e.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hb)

@[simp] theorem unlabeledEdgeCount_toFiniteUnlabeled {k : ℕ} (F : SimpleGraph (Fin k))
    [DecidableRel F.Adj] :
    unlabeledEdgeCount (toFiniteUnlabeled F) = F.edgeFinset.card := by
  change F.edgeSet.ncard = F.edgeFinset.card
  rw [← SimpleGraph.coe_edgeFinset F, Set.ncard_coe_finset]

/-- A partition (equivalence relation) `ρ` on `V` is an *independent-set partition* of `H` if no
two equivalent vertices are adjacent in `H` (Section 6). -/
@[expose] def IsIndepPartition {V : Type*} (H : SimpleGraph V) (ρ : Setoid V) : Prop :=
  ∀ ⦃u v : V⦄, ρ.r u v → ¬H.Adj u v

/-- The *quotient graph* `H / ρ` obtained by contracting each equivalence class of `ρ` to a single
vertex (Section 6). -/
@[expose] def quotientGraph {V : Type*} (H : SimpleGraph V) (ρ : Setoid V) :
    SimpleGraph (Quotient ρ) where
  Adj a b := a ≠ b ∧ ∃ u v : V, Quotient.mk ρ u = a ∧ Quotient.mk ρ v = b ∧ H.Adj u v
  symm := ⟨by
    rintro a b ⟨hne, u, v, rfl, rfl, huv⟩
    exact ⟨hne.symm, v, u, rfl, rfl, huv.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem quotientGraph_adj_iff {V : Type*} (H : SimpleGraph V) (ρ : Setoid V) (a b : Quotient ρ) :
    (quotientGraph H ρ).Adj a b ↔
      a ≠ b ∧ ∃ u v : V, Quotient.mk ρ u = a ∧ Quotient.mk ρ v = b ∧ H.Adj u v := by
  rfl

/-- `F` is a *quotient* of `H` (`F ⪯ H`) if `F ≃g H / ρ` for some independent-set partition `ρ` of
`H` (Section 6). -/
@[expose] def IsQuotient {W V : Type*} (F : SimpleGraph W) (H : SimpleGraph V) : Prop :=
  ∃ ρ : Setoid V, IsIndepPartition H ρ ∧ Nonempty (F ≃g quotientGraph H ρ)

/-- `U : FiniteUnlabeledGraph` is a quotient of `H` if its representative is a quotient of `H`. -/
@[expose] def IsQuotientUnlabeled {V : Type*} (U : FiniteUnlabeledGraph) (H : SimpleGraph V) :
    Prop :=
  ∃ F : SimpleGraph (Fin U.1), toFiniteUnlabeled F = U ∧ IsQuotient F H

/-- By Dvořák's characterization (Section 6), a graph invariant `Ψ` is *determined by `k`-WL* if
every pair of finite graphs indistinguishable by homomorphisms from graphs of treewidth `≤ k`
receives the same value under `Ψ`. -/
@[expose] def IsWLDetermined (k : ℕ) (Ψ : GraphInvariant ℝ) : Prop :=
  ∀ {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
    SimpleGraph.IsHomIndistinguishable
        (fun {U : Type} (F : SimpleGraph U) => F.HasTreewidthLe k) G H →
      Ψ.eval G = Ψ.eval H

/-- The *Weisfeiler-Leman dimension* of a graph invariant `Ψ` (Section 6), defined as the least
`k : ℕ` such that `Ψ` is determined by `k`-WL (agreeing with `min {k ≥ 1 | IsWLDetermined k Ψ}`
whenever `1 ≤ wlDim Ψ`, see `wlDim_eq_sInf_one_le`). -/
noncomputable def wlDim (Ψ : GraphInvariant ℝ) : ℕ :=
  sInf {k : ℕ | IsWLDetermined k Ψ}

/-- A `GraphInvariant ℝ` is a *graph motif parameter* (Section 6) if it is a finite linear
combination of homomorphism counts `#Hom(F → ⋆)`. -/
@[expose] def IsGraphMotifParam (Ψ : GraphInvariant ℝ) : Prop :=
  ∃ (ℒ : Finset FiniteUnlabeledGraph) (α : FiniteUnlabeledGraph → ℝ),
    ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      Ψ.eval G = ∑ F ∈ ℒ, α F * (unlabeledHomCount F G : ℝ)

theorem IsWLDetermined.mono {k₁ k₂ : ℕ} {Ψ : GraphInvariant ℝ} (hle : k₁ ≤ k₂)
    (h : IsWLDetermined k₁ Ψ) : IsWLDetermined k₂ Ψ := by
  intro V W _ _ G H hInd
  exact h G H (hInd.mono fun _ hF => hF.mono hle)

theorem wlDim_le_of_isWLDetermined {k : ℕ} {Ψ : GraphInvariant ℝ} (h : IsWLDetermined k Ψ) :
    wlDim Ψ ≤ k :=
  Nat.sInf_le h

theorem isWLDetermined_wlDim {Ψ : GraphInvariant ℝ} (hne : ∃ k, IsWLDetermined k Ψ) :
    IsWLDetermined (wlDim Ψ) Ψ :=
  Nat.sInf_mem (s := {k : ℕ | IsWLDetermined k Ψ}) hne

theorem wlDim_eq_sInf_one_le {Ψ : GraphInvariant ℝ} (hpos : 1 ≤ wlDim Ψ)
    (hne : ∃ k, IsWLDetermined k Ψ) :
    wlDim Ψ = sInf {k : ℕ | 1 ≤ k ∧ IsWLDetermined k Ψ} := by
  have hmem : IsWLDetermined (wlDim Ψ) Ψ := isWLDetermined_wlDim hne
  have hmem' : 1 ≤ sInf {k : ℕ | 1 ≤ k ∧ IsWLDetermined k Ψ} ∧
      IsWLDetermined (sInf {k : ℕ | 1 ≤ k ∧ IsWLDetermined k Ψ}) Ψ :=
    Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ IsWLDetermined k Ψ}) ⟨wlDim Ψ, hpos, hmem⟩
  apply le_antisymm
  · exact wlDim_le_of_isWLDetermined hmem'.2
  · exact Nat.sInf_le ⟨hpos, hmem⟩

end Definitions

/-! ### Homomorphism-Distinguishing Closure of Bounded Treewidth -/

section TreewidthHomClosed

private theorem hasTreewidthLe_connectedComponent {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : G.HasTreewidthLe k) (C : G.ConnectedComponent) :
    C.toSimpleGraph.HasTreewidthLe k := by
  obtain ⟨q, hbd⟩ := hasTreewidthLe_iff_exists_hasBoundedDepthTreewidth.mp h
  have hcop := (isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G (k + 1) q).mpr hbd
  have hC := (isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth
    C.toSimpleGraph (k + 1) q).mp (hcop.connectedComponent C)
  exact hasTreewidthLe_of_hasBoundedDepthTreewidth (by omega) hC

private theorem hasTreewidthLe_iff_forall_connectedComponent {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    G.HasTreewidthLe k ↔ ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasTreewidthLe k := by
  classical
  constructor
  · exact fun h C => hasTreewidthLe_connectedComponent h C
  · intro hall
    have hex : ∀ C : G.ConnectedComponent,
        ∃ q : ℕ, C.toSimpleGraph.HasBoundedDepthTreewidth (k + 1) q :=
      fun C => hasTreewidthLe_iff_exists_hasBoundedDepthTreewidth.mp (hall C)
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let q : G.ConnectedComponent → ℕ := fun C => (hex C).choose
    let Q : ℕ := Finset.univ.sup q
    have hcop_all : ∀ C : G.ConnectedComponent,
        C.toSimpleGraph.IsVertexPlacementCopWin (k + 1) Q := by
      intro C
      have hCbd : C.toSimpleGraph.HasBoundedDepthTreewidth (k + 1) Q :=
        ((hex C).choose_spec).mono_depth (Finset.le_sup (f := q) (Finset.mem_univ C))
      exact (isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth _ _ _).mpr hCbd
    have hGcop : G.IsVertexPlacementCopWin (k + 1) Q :=
      (isVertexPlacementCopWin_iff_forall_connectedComponent G (k + 1) Q).mpr hcop_all
    have hGbd : G.HasBoundedDepthTreewidth (k + 1) Q :=
      (isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G (k + 1) Q).mp hGcop
    exact hasTreewidthLe_of_hasBoundedDepthTreewidth (by omega) hGbd

/-- The class of finite graphs of treewidth at most `k` is homomorphism-distinguishing closed
(for every `k : ℕ`), proved via bounded-depth treewidth and Cai–Fürer–Immerman oddomorphism
pullbacks under standard Lean axioms. -/
theorem isHomDistinguishingClosed_hasTreewidthLe (k : ℕ) :
    SimpleGraph.IsHomDistinguishingClosed.{0}
      (fun {U : Type} (G : SimpleGraph U) => G.HasTreewidthLe k) := by
  classical
  rw [isHomDistinguishingClosed_iff]
  intro U _ F hnF
  have hcomp_not : ¬∀ C : F.ConnectedComponent, C.toSimpleGraph.HasTreewidthLe k :=
    fun h => hnF ((hasTreewidthLe_iff_forall_connectedComponent F k).mpr h)
  push Not at hcomp_not
  obtain ⟨C₀, hC₀⟩ := hcomp_not
  let F₀ : SimpleGraph C₀ := C₀.toSimpleGraph
  have hF₀_conn : F₀.Connected := C₀.connected_toSimpleGraph
  have hF₀_ne_bot : F₀ ≠ ⊥ := by
    intro hbot
    apply hC₀
    rw [← treewidth_le_iff]
    change F₀.treewidth ≤ k
    rw [hbot, treewidth_bot]
    exact Nat.zero_le k
  have hF₀_adj : ∃ u₀ w₀ : C₀, F₀.Adj u₀ w₀ := by
    by_contra! h
    apply hF₀_ne_bot
    ext a b
    exact iff_false_intro (h a b)
  obtain ⟨u₀, _, _⟩ := hF₀_adj
  let _ : Fintype C₀ := Fintype.ofFinite C₀
  let G₀ := cfiGraph F₀ (0 : C₀ → ZMod 2)
  let H₀ := cfiGraph F₀ (Pi.single u₀ (1 : ZMod 2))
  let N : ℕ := Nat.card U
  let K : SimpleGraph (Fin N) := completeGraph (Fin N)
  let V : Type := CFIVertex F₀ (0 : C₀ → ZMod 2) ⊕ Fin N
  let W : Type := CFIVertex F₀ (Pi.single u₀ (1 : ZMod 2)) ⊕ Fin N
  have _ : Finite V := inferInstanceAs (Finite (CFIVertex F₀ (0 : C₀ → ZMod 2) ⊕ Fin N))
  have _ : Finite W :=
    inferInstanceAs (Finite (CFIVertex F₀ (Pi.single u₀ (1 : ZMod 2)) ⊕ Fin N))
  let G : SimpleGraph V := G₀ ⊕g K
  let H : SimpleGraph W := H₀ ⊕g K
  have hInd₀ : IsHomIndistinguishable
      (fun {X : Type} (A : SimpleGraph X) => A.HasTreewidthLe k) G₀ H₀ := by
    refine isHomIndistinguishable_of_connectedComponent
      (fun A hA C => hasTreewidthLe_connectedComponent hA C) ?_
    intro X _ A _ hA
    by_contra hne
    obtain ⟨A', hle, φ, _, hodd⟩ :=
      exists_isOddomorphism_of_card_hom_cfiGraph_ne (Ne.symm hne)
    have hA'_tw : A'.HasTreewidthLe k := hA.anti hle
    obtain ⟨q, hA'_bd⟩ := hasTreewidthLe_iff_exists_hasBoundedDepthTreewidth.mp hA'_tw
    have hA'_mon : A'.IsMonVertexPlacementCopWin (k + 1) q :=
      isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth hA'_bd
    have hF₀_win : F₀.IsVertexPlacementCopWin (k + 1) q :=
      hA'_mon.isVertexPlacementCopWin_of_isOddomorphism hodd hF₀_conn
    have hF₀_bd : F₀.HasBoundedDepthTreewidth (k + 1) q :=
      (isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth F₀ (k + 1) q).mp hF₀_win
    exact hC₀ (hasTreewidthLe_of_hasBoundedDepthTreewidth (by omega) hF₀_bd)
  have hInd : IsHomIndistinguishable
      (fun {X : Type} (A : SimpleGraph X) => A.HasTreewidthLe k) G H :=
    isHomIndistinguishable_sum_right K
      (fun A hA C => hasTreewidthLe_connectedComponent hA C) hInd₀
  have hlt : Nat.card (F →g H) < Nat.card (F →g G) := by
    refine card_hom_sum_right_lt_of_connectedComponents F K ?_ ?_ ?_
    · intro C
      exact card_hom_cfiGraph_le F₀ C.toSimpleGraph (Pi.single u₀ (1 : ZMod 2))
    · intro C
      let _ : Fintype U := Fintype.ofFinite U
      let _ : Fintype C := Fintype.ofFinite C
      have hcard_le : Fintype.card C ≤ N := by
        dsimp [N]
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective (fun x : C => x.1) Subtype.coe_injective
      let f : C → Fin N := fun x => Fin.castLE hcard_le (Fintype.equivFin C x)
      have hf : Function.Injective f :=
        (Fin.castLE_injective hcard_le).comp (Fintype.equivFin C).injective
      have _ : Nonempty (C.toSimpleGraph →g K) := ⟨⟨f, fun {a b} hab => hf.ne hab.ne⟩⟩
      exact Nat.card_pos
    · exact ⟨C₀, card_hom_cfiGraph_lt_self F₀ u₀⟩
  exact ⟨V, W, inferInstance, inferInstance, G, H, hInd, hlt.ne.symm⟩

end TreewidthHomClosed

end Papers.arxiv_2407_07051
