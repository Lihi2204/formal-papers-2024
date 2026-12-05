module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.TensorFrame
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2406_17505.HeatAndLattice
public import Papers.arxiv_2406_17505.HeatSemigroups
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.Analysis.Normed.Lp.Reindex
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Iso

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Graph Cartesian Product, Tensor Semigroup Factorization, and Lattice Heat Kernels

This module formalizes **Lemma 6.5** and its application to integer grid
lattices $L^D$ from Section 6.4 of Gong, Li, and Liu (*Discrete trace formulas and holomorphic
functional calculus for the adjacency matrix of regular graphs*, `arXiv:2406.17505v3`) for
general (possibly infinite, multi-edge/multi-loop) regular Serre graphs and simple graphs under
standard Lean axioms:

- `serreBoxProd`: Cartesian (box) product of two `TauCeti.SerreGraph`s, with
  `simpleGraph_boxProd_toSerreGraph_iso`, `isLocallyFinite_serreBoxProd`,
  `isRegular_serreBoxProd`, `isRegular_serreBoxProd_add`, `nbwCount_one_serreBoxProd`, and
  `adjMatrix_serreBoxProd`.
- `lpKronOp`: tensor product of bounded operators on $\ell^2(V_1, \mathbb{C})$ and
  $\ell^2(V_2, \mathbb{C})$ via `HilbertTensor.lpTwoEquiv` and `HilbertTensor.mapL`, together with
  the abstract and $\ell^2$ commuting exponential identities `exp_smul_mapL_add` and
  `exp_smul_lpKronOp_add`.
- `adjOp_serreBoxProd`, `laplacianOp_serreBoxProd`, `exp_smul_adjOp_serreBoxProd`,
  `exp_smul_laplacianOp_serreBoxProd`, and `exp_neg_smul_laplacianOp_serreBoxProd` (`Lemma 6.5`
  on general regular Serre graphs), plus `serreIsoLpEquiv` and the `SimpleGraph.boxProd` versions
  `exp_smul_adjOp_simpleGraph_boxProd` and `exp_smul_laplacianOp_simpleGraph_boxProd`.
- `latticeGraph_succ_iso_serreBoxProd`,
  `inner_single_exp_neg_smul_laplacianOp_latticeGraph_succ_eq_mul` (application of `Lemma 6.5` to
  $L^{D + 1} \cong L^1 \mathbin{\square} L^D$), and the infinite-graph non-vacuity witness
  `exists_infinite_serreBoxProd_exp_factorization`.
-/

public section

namespace Papers.arxiv_2406_17505

open Filter TauCeti TauCeti.SerreGraph Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Graph Cartesian Product on `TauCeti.SerreGraph` -/

section SerreBoxProd

universe u₁ v₁ u₂ v₂

/-- Cartesian (box) product of two Serre graphs `Γ₁` and `Γ₂`: vertices are pairs `(v₁, v₂)` and
darts are `(Γ₁.E × Γ₂.V) ⊕ (Γ₁.V × Γ₂.E)`, with source and reversal acting on the active factor
while fixing the passive vertex. -/
@[expose] def serreBoxProd (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂}) :
    SerreGraph where
  V := Γ₁.V × Γ₂.V
  E := (Γ₁.E × Γ₂.V) ⊕ (Γ₁.V × Γ₂.E)
  src
    | Sum.inl (e₁, v₂) => (Γ₁.src e₁, v₂)
    | Sum.inr (v₁, e₂) => (v₁, Γ₂.src e₂)
  rev
    | Sum.inl (e₁, v₂) => Sum.inl (Γ₁.rev e₁, v₂)
    | Sum.inr (v₁, e₂) => Sum.inr (v₁, Γ₂.rev e₂)
  rev_rev e := by
    rcases e with ⟨e₁, v₂⟩ | ⟨v₁, e₂⟩
    · simp [Γ₁.rev_rev]
    · simp [Γ₂.rev_rev]
  rev_ne e := by
    rcases e with ⟨e₁, v₂⟩ | ⟨v₁, e₂⟩
    · intro h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact Γ₁.rev_ne e₁ h.1
    · intro h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact Γ₂.rev_ne e₂ h.2

/-- Source of an `inl` dart in `serreBoxProd Γ₁ Γ₂`. -/
@[simp] theorem serreBoxProd_src_inl (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (e₁ : Γ₁.E) (v₂ : Γ₂.V) :
    (serreBoxProd Γ₁ Γ₂).src (Sum.inl (e₁, v₂)) = (Γ₁.src e₁, v₂) := rfl

/-- Source of an `inr` dart in `serreBoxProd Γ₁ Γ₂`. -/
@[simp] theorem serreBoxProd_src_inr (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (v₁ : Γ₁.V) (e₂ : Γ₂.E) :
    (serreBoxProd Γ₁ Γ₂).src (Sum.inr (v₁, e₂)) = (v₁, Γ₂.src e₂) := rfl

/-- Reverse of an `inl` dart in `serreBoxProd Γ₁ Γ₂`. -/
@[simp] theorem serreBoxProd_rev_inl (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (e₁ : Γ₁.E) (v₂ : Γ₂.V) :
    (serreBoxProd Γ₁ Γ₂).rev (Sum.inl (e₁, v₂)) = Sum.inl (Γ₁.rev e₁, v₂) := rfl

/-- Reverse of an `inr` dart in `serreBoxProd Γ₁ Γ₂`. -/
@[simp] theorem serreBoxProd_rev_inr (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (v₁ : Γ₁.V) (e₂ : Γ₂.E) :
    (serreBoxProd Γ₁ Γ₂).rev (Sum.inr (v₁, e₂)) = Sum.inr (v₁, Γ₂.rev e₂) := rfl

/-- Target of an `inl` dart in `serreBoxProd Γ₁ Γ₂`. -/
@[simp] theorem serreBoxProd_tgt_inl (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (e₁ : Γ₁.E) (v₂ : Γ₂.V) :
    (serreBoxProd Γ₁ Γ₂).tgt (Sum.inl (e₁, v₂)) = (Γ₁.tgt e₁, v₂) := rfl

/-- Target of an `inr` dart in `serreBoxProd Γ₁ Γ₂`. -/
@[simp] theorem serreBoxProd_tgt_inr (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (v₁ : Γ₁.V) (e₂ : Γ₂.E) :
    (serreBoxProd Γ₁ Γ₂).tgt (Sum.inr (v₁, e₂)) = (v₁, Γ₂.tgt e₂) := rfl

private noncomputable def simpleGraphBoxProdDartEquiv {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (SimpleGraph.boxProd G₁ G₂).Dart ≃ (G₁.Dart × V₂) ⊕ (V₁ × G₂.Dart) :=
  { toFun := fun d ↦
      let _ : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
      if h : G₁.Adj d.fst.1 d.snd.1 then
        Sum.inl (⟨(d.fst.1, d.snd.1), h⟩, d.fst.2)
      else
        Sum.inr (d.fst.1, ⟨(d.fst.2, d.snd.2), by
          rcases d.adj with h1 | h2
          · exact absurd h1.1 h
          · exact h2.1⟩)
    invFun := fun
      | Sum.inl (d₁, v₂) => ⟨((d₁.fst, v₂), (d₁.snd, v₂)), Or.inl ⟨d₁.adj, rfl⟩⟩
      | Sum.inr (v₁, d₂) => ⟨((v₁, d₂.fst), (v₁, d₂.snd)), Or.inr ⟨d₂.adj, rfl⟩⟩
    left_inv := fun d ↦ by
      dsimp only
      split_ifs with h1
      · rcases d.adj with h | h
        · exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext rfl h.2))
        · exact absurd h1 (h.2 ▸ G₁.loopless.irrefl _)
      · rcases d.adj with h | h
        · exact absurd h.1 h1
        · exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext h.2 rfl))
    right_inv := by
      rintro (⟨d₁, v₂⟩ | ⟨v₁, d₂⟩) <;> dsimp only <;> split_ifs with h
      · rfl
      · exact absurd d₁.adj h
      · exact absurd h (G₁.loopless.irrefl v₁)
      · rfl }

private theorem simpleGraphBoxProdDartEquiv_apply {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (d : (SimpleGraph.boxProd G₁ G₂).Dart) :
    simpleGraphBoxProdDartEquiv G₁ G₂ d =
      let _ : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
      if h : G₁.Adj d.fst.1 d.snd.1 then
        Sum.inl (⟨(d.fst.1, d.snd.1), h⟩, d.fst.2)
      else
        Sum.inr (d.fst.1, ⟨(d.fst.2, d.snd.2), by
          rcases d.adj with h1 | h2
          · exact absurd h1.1 h
          · exact h2.1⟩) := rfl

open _root_.SimpleGraph in
/-- Canonical Serre-graph isomorphism identifying `(G₁ □ G₂).toSerreGraph` with
`serreBoxProd G₁.toSerreGraph G₂.toSerreGraph`. -/
noncomputable def simpleGraph_boxProd_toSerreGraph_iso {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ □ G₂).toSerreGraph.Iso (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph) where
  equivV := Equiv.refl (V₁ × V₂)
  equivE := simpleGraphBoxProdDartEquiv G₁ G₂
  map_src d := by
    change (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph).src
        (simpleGraphBoxProdDartEquiv G₁ G₂ d) = (Equiv.refl (V₁ × V₂)) d.fst
    rw [simpleGraphBoxProdDartEquiv_apply]
    dsimp only
    split_ifs <;> rfl
  map_rev d := by
    let d' : (G₁ □ G₂).Dart := d
    change (simpleGraphBoxProdDartEquiv G₁ G₂) d'.symm =
      (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph).rev (simpleGraphBoxProdDartEquiv G₁ G₂ d')
    rw [simpleGraphBoxProdDartEquiv_apply, simpleGraphBoxProdDartEquiv_apply]
    dsimp only
    split_ifs with h1 h2 h2
    · rcases d'.adj with h | h
      · exact congrArg Sum.inl (Prod.ext (SimpleGraph.Dart.ext _ _ rfl) h.2.symm)
      · exact absurd (h.2 ▸ h2) (G₁.loopless.irrefl _)
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rcases d'.adj with h | h
      · exact absurd h.1 h2
      · exact congrArg Sum.inr (Prod.ext h.2.symm (SimpleGraph.Dart.ext _ _ rfl))

/-- Vertex bijection of `simpleGraph_boxProd_toSerreGraph_iso` is the identity equivalence. -/
theorem simpleGraph_boxProd_toSerreGraph_iso_equivV {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (simpleGraph_boxProd_toSerreGraph_iso G₁ G₂).equivV = Equiv.refl (V₁ × V₂) := by rfl

private def outDartsSerreBoxProdEquiv (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (u₁ : Γ₁.V) (u₂ : Γ₂.V) :
    outDarts (serreBoxProd Γ₁ Γ₂) (u₁, u₂) ≃ outDarts Γ₁ u₁ ⊕ outDarts Γ₂ u₂ where
  toFun
    | ⟨Sum.inl (e₁, _), he⟩ => Sum.inl ⟨e₁, congrArg Prod.fst he⟩
    | ⟨Sum.inr (_, e₂), he⟩ => Sum.inr ⟨e₂, congrArg Prod.snd he⟩
  invFun
    | Sum.inl ⟨e₁, he₁⟩ => ⟨Sum.inl (e₁, u₂), Prod.ext he₁ rfl⟩
    | Sum.inr ⟨e₂, he₂⟩ => ⟨Sum.inr (u₁, e₂), Prod.ext rfl he₂⟩
  left_inv := by
    rintro ⟨⟨e₁, v₂⟩ | ⟨v₁, e₂⟩, he⟩
    · have h2 : v₂ = u₂ := congrArg Prod.snd he
      subst h2; rfl
    · have h1 : v₁ = u₁ := congrArg Prod.fst he
      subst h1; rfl
  right_inv := by
    rintro (⟨e₁, he₁⟩ | ⟨e₂, he₂⟩) <;> rfl

/-- The Cartesian product of two locally finite Serre graphs is locally finite. -/
theorem isLocallyFinite_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    (h₁ : IsLocallyFinite Γ₁) (h₂ : IsLocallyFinite Γ₂) :
    IsLocallyFinite (serreBoxProd Γ₁ Γ₂) := by
  rintro ⟨u₁, u₂⟩
  have : Finite (outDarts Γ₁ u₁) := (h₁ u₁).to_subtype
  have : Finite (outDarts Γ₂ u₂) := (h₂ u₂).to_subtype
  rw [← Set.finite_coe_iff]
  exact (Equiv.finite_iff (outDartsSerreBoxProdEquiv Γ₁ Γ₂ u₁ u₂)).mpr inferInstance

/-- The Cartesian product of a `d₁`-regular and a `d₂`-regular Serre graph is
`(d₁ + d₂)`-regular. -/
theorem isRegular_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {d₁ d₂ : ℕ} (h₁ : IsRegular Γ₁ d₁) (h₂ : IsRegular Γ₂ d₂) :
    IsRegular (serreBoxProd Γ₁ Γ₂) (d₁ + d₂) := by
  rintro ⟨u₁, u₂⟩
  refine ⟨isLocallyFinite_serreBoxProd h₁.isLocallyFinite h₂.isLocallyFinite (u₁, u₂), ?_⟩
  have : Finite (outDarts Γ₁ u₁) := (h₁ u₁).1.to_subtype
  have : Finite (outDarts Γ₂ u₂) := (h₂ u₂).1.to_subtype
  rw [← Nat.card_coe_set_eq, Nat.card_congr (outDartsSerreBoxProdEquiv Γ₁ Γ₂ u₁ u₂),
    Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    h₁.ncard_outDarts, h₂.ncard_outDarts]

/-- Regularity of `serreBoxProd Γ₁ Γ₂` in the `(q + 1)`-regular parameterization used by `adjOp`
and `laplacianOp`. -/
theorem isRegular_serreBoxProd_add {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {q₁ q₂ : ℕ} (h₁ : IsRegular Γ₁ (q₁ + 1)) (h₂ : IsRegular Γ₂ (q₂ + 1)) :
    IsRegular (serreBoxProd Γ₁ Γ₂) ((q₁ + q₂ + 1) + 1) := by
  have hreg := isRegular_serreBoxProd h₁ h₂
  rwa [show (q₁ + 1) + (q₂ + 1) = (q₁ + q₂ + 1) + 1 by omega] at hreg

private def prodOneDartEquiv (Γ₁ : SerreGraph.{u₁, v₁}) (Γ₂ : SerreGraph.{u₂, v₂})
    (u₁ v₁ : Γ₁.V) (u₂ v₂ : Γ₂.V) :
    {e : (serreBoxProd Γ₁ Γ₂).E //
        (serreBoxProd Γ₁ Γ₂).src e = (u₁, u₂) ∧ (serreBoxProd Γ₁ Γ₂).tgt e = (v₁, v₂)} ≃
      ({e₁ : Γ₁.E // Γ₁.src e₁ = u₁ ∧ Γ₁.tgt e₁ = v₁} × { _x : Unit // u₂ = v₂ }) ⊕
        ({ _x : Unit // u₁ = v₁ } × {e₂ : Γ₂.E // Γ₂.src e₂ = u₂ ∧ Γ₂.tgt e₂ = v₂}) where
  toFun
    | ⟨Sum.inl (e₁, _), hs, ht⟩ =>
      Sum.inl (⟨e₁, congrArg Prod.fst hs, congrArg Prod.fst ht⟩,
        ⟨(), (congrArg Prod.snd hs).symm.trans (congrArg Prod.snd ht)⟩)
    | ⟨Sum.inr (_, e₂), hs, ht⟩ =>
      Sum.inr (⟨(), (congrArg Prod.fst hs).symm.trans (congrArg Prod.fst ht)⟩,
        ⟨e₂, congrArg Prod.snd hs, congrArg Prod.snd ht⟩)
  invFun
    | Sum.inl (⟨e₁, hs₁, ht₁⟩, ⟨_, h₂⟩) =>
      ⟨Sum.inl (e₁, u₂), Prod.ext hs₁ rfl, Prod.ext ht₁ h₂⟩
    | Sum.inr (⟨_, h₁⟩, ⟨e₂, hs₂, ht₂⟩) =>
      ⟨Sum.inr (u₁, e₂), Prod.ext rfl hs₂, Prod.ext h₁ ht₂⟩
  left_inv := by
    rintro ⟨⟨e₁, w₂⟩ | ⟨w₁, e₂⟩, hs, ht⟩
    · have h2 : w₂ = u₂ := congrArg Prod.snd hs
      subst h2; rfl
    · have h1 : w₁ = u₁ := congrArg Prod.fst hs
      subst h1; rfl
  right_inv := by
    rintro (⟨⟨e₁, hs₁, ht₁⟩, ⟨⟨⟩, h₂⟩⟩ | ⟨⟨⟨⟩, h₁⟩, ⟨e₂, hs₂, ht₂⟩⟩) <;> rfl

/-- One-step walk count decomposition on `serreBoxProd` for locally finite Serre graphs. -/
theorem nbwCount_one_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    [DecidableEq Γ₁.V] [DecidableEq Γ₂.V]
    (h₁ : IsLocallyFinite Γ₁) (h₂ : IsLocallyFinite Γ₂)
    (u₁ v₁ : Γ₁.V) (u₂ v₂ : Γ₂.V) :
    nbwCount (serreBoxProd Γ₁ Γ₂) 1 (u₁, u₂) (v₁, v₂) =
      nbwCount Γ₁ 1 u₁ v₁ * (if u₂ = v₂ then 1 else 0) +
        (if u₁ = v₁ then 1 else 0) * nbwCount Γ₂ 1 u₂ v₂ := by
  have hfin₁ : Finite {e₁ : Γ₁.E // Γ₁.src e₁ = u₁ ∧ Γ₁.tgt e₁ = v₁} :=
    @Finite.of_injective _ _ (h₁ u₁).to_subtype
      (fun e ↦ (⟨e.1, e.2.1⟩ : outDarts Γ₁ u₁))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : outDarts Γ₁ u₁ → Γ₁.E) h)
  have hfin₂ : Finite {e₂ : Γ₂.E // Γ₂.src e₂ = u₂ ∧ Γ₂.tgt e₂ = v₂} :=
    @Finite.of_injective _ _ (h₂ u₂).to_subtype
      (fun e ↦ (⟨e.1, e.2.1⟩ : outDarts Γ₂ u₂))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : outDarts Γ₂ u₂ → Γ₂.E) h)
  have hunit₁ : Nat.card { _x : Unit // u₁ = v₁ } = if u₁ = v₁ then 1 else 0 := by
    split_ifs with h
    · have : Subsingleton { _x : Unit // u₁ = v₁ } := ⟨fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ↦ rfl⟩
      have : Nonempty { _x : Unit // u₁ = v₁ } := ⟨⟨(), h⟩⟩
      exact Nat.card_unique
    · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hc⟩ ↦ h hc⟩)
  have hunit₂ : Nat.card { _x : Unit // u₂ = v₂ } = if u₂ = v₂ then 1 else 0 := by
    split_ifs with h
    · have : Subsingleton { _x : Unit // u₂ = v₂ } := ⟨fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ↦ rfl⟩
      have : Nonempty { _x : Unit // u₂ = v₂ } := ⟨⟨(), h⟩⟩
      exact Nat.card_unique
    · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hc⟩ ↦ h hc⟩)
  let : Finite {e₁ : Γ₁.E // Γ₁.src e₁ = u₁ ∧ Γ₁.tgt e₁ = v₁} := hfin₁
  let : Finite {e₂ : Γ₂.E // Γ₂.src e₂ = u₂ ∧ Γ₂.tgt e₂ = v₂} := hfin₂
  let p : (serreBoxProd Γ₁ Γ₂).V := (u₁, u₂)
  let q : (serreBoxProd Γ₁ Γ₂).V := (v₁, v₂)
  have h0 : nbwCount (serreBoxProd Γ₁ Γ₂) 1 p q =
      Nat.card {e : (serreBoxProd Γ₁ Γ₂).E //
        (serreBoxProd Γ₁ Γ₂).src e = p ∧ (serreBoxProd Γ₁ Γ₂).tgt e = q} := by
    rw [nbwCount_one, ← Nat.card_coe_set_eq]; rfl
  rw [h0, nbwCount_one, nbwCount_one, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (prodOneDartEquiv Γ₁ Γ₂ u₁ v₁ u₂ v₂),
    Nat.card_sum, Nat.card_prod, Nat.card_prod, hunit₁, hunit₂]
  rfl

/-- Adjacency kernel decomposition $A(u, v) = A_1(u_1, v_1)\delta_{u_2,v_2} +
\delta_{u_1,v_1} A_2(u_2, v_2)$ on `serreBoxProd` for locally finite Serre graphs. -/
theorem adjMatrix_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    [DecidableEq Γ₁.V] [DecidableEq Γ₂.V]
    (h₁ : IsLocallyFinite Γ₁) (h₂ : IsLocallyFinite Γ₂)
    (u₁ v₁ : Γ₁.V) (u₂ v₂ : Γ₂.V) :
    adjMatrix (serreBoxProd Γ₁ Γ₂) (u₁, u₂) (v₁, v₂) =
      adjMatrix Γ₁ u₁ v₁ * (if u₂ = v₂ then 1 else 0) +
        (if u₁ = v₁ then 1 else 0) * adjMatrix Γ₂ u₂ v₂ := by
  have hnat := nbwCount_one_serreBoxProd h₁ h₂ u₁ v₁ u₂ v₂
  let p : (serreBoxProd Γ₁ Γ₂).V := (u₁, u₂)
  let q : (serreBoxProd Γ₁ Γ₂).V := (v₁, v₂)
  change adjMatrix (serreBoxProd Γ₁ Γ₂) p q = _
  simp only [adjMatrix_def, nbwMatrix_def]
  rw [show nbwCount (serreBoxProd Γ₁ Γ₂) 1 p q = _ from hnat]
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
  · simp only [h1, h2, ite_true, mul_one, one_mul, Nat.cast_add]
  · simp only [h1, h2, ite_true, ite_false, mul_zero, one_mul, Nat.cast_zero, Nat.cast_add]
  · simp only [h1, h2, ite_true, ite_false, mul_one, zero_mul, Nat.cast_zero, Nat.cast_add]
  · simp only [h1, h2, ite_false, mul_zero, zero_mul, add_zero, Nat.cast_zero]

end SerreBoxProd

/-! ### 2. Tensor Product of Bounded $\ell^2$ Operators and Exponentials -/

section LpKronOp

/-- Tensor product $S \otimes T$ of bounded linear operators on $\ell^2(V_1, \mathbb{C})$ and
$\ell^2(V_2, \mathbb{C})$, realized on $\ell^2(V_1 \times V_2, \mathbb{C})$ via
`HilbertTensor.lpTwoEquiv` and `HilbertTensor.mapL`. -/
noncomputable def lpKronOp {V₁ V₂ : Type*}
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
  (HilbertTensor.lpTwoEquiv (𝕜 := ℂ) (ι₁ := V₁) (ι₂ := V₂) :
      HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2) (lp (fun _ : V₂ ↦ ℂ) 2) →L[ℂ]
        lp (fun _ : V₁ × V₂ ↦ ℂ) 2) ∘L
    HilbertTensor.mapL S T ∘L
    ((HilbertTensor.lpTwoEquiv (𝕜 := ℂ) (ι₁ := V₁) (ι₂ := V₂)).symm :
      lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ]
        HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2) (lp (fun _ : V₂ ↦ ℂ) 2))

/-- Definitional unfolding of `lpKronOp`. -/
theorem lpKronOp_def {V₁ V₂ : Type*}
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lpKronOp S T =
      (HilbertTensor.lpTwoEquiv (𝕜 := ℂ) (ι₁ := V₁) (ι₂ := V₂) :
          HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2) (lp (fun _ : V₂ ↦ ℂ) 2) →L[ℂ]
            lp (fun _ : V₁ × V₂ ↦ ℂ) 2) ∘L
        HilbertTensor.mapL S T ∘L
        ((HilbertTensor.lpTwoEquiv (𝕜 := ℂ) (ι₁ := V₁) (ι₂ := V₂)).symm :
          lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ]
            HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2) (lp (fun _ : V₂ ↦ ℂ) 2)) := by rfl

/-- Evaluation of `lpKronOp S T` on `f : lp (fun _ : V₁ × V₂ ↦ ℂ) 2`. -/
theorem lpKronOp_apply {V₁ V₂ : Type*}
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2)
    (f : lp (fun _ : V₁ × V₂ ↦ ℂ) 2) :
    lpKronOp S T f =
      HilbertTensor.lpTwoEquiv (HilbertTensor.mapL S T (HilbertTensor.lpTwoEquiv.symm f)) := by
  rfl

/-- Tensor product of identity operators equals the identity operator. -/
@[simp] theorem lpKronOp_one_one {V₁ V₂ : Type*} :
    lpKronOp (1 : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
      (1 : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) = 1 := by
  ext1 f
  rw [lpKronOp_apply, HilbertTensor.mapL_one_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Multiplicativity of `lpKronOp` with respect to operator composition. -/
theorem lpKronOp_mul {V₁ V₂ : Type*}
    (S₁ S₂ : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T₁ T₂ : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lpKronOp (S₁ * S₂) (T₁ * T₂) = lpKronOp S₁ T₁ * lpKronOp S₂ T₂ := by
  ext1 f
  rw [lpKronOp_apply, HilbertTensor.mapL_mul]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, lpKronOp_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- Left additivity of `lpKronOp`. -/
theorem lpKronOp_add_left {V₁ V₂ : Type*}
    (S₁ S₂ : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lpKronOp (S₁ + S₂) T = lpKronOp S₁ T + lpKronOp S₂ T := by
  ext1 f
  simp only [lpKronOp_apply, HilbertTensor.mapL_add_left, add_apply, map_add]

/-- Right additivity of `lpKronOp`. -/
theorem lpKronOp_add_right {V₁ V₂ : Type*}
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T₁ T₂ : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lpKronOp S (T₁ + T₂) = lpKronOp S T₁ + lpKronOp S T₂ := by
  ext1 f
  simp only [lpKronOp_apply, HilbertTensor.mapL_add_right, add_apply, map_add]

/-- Left scalar linearity of `lpKronOp`. -/
theorem lpKronOp_smul_left {V₁ V₂ : Type*} (c : ℂ)
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lpKronOp (c • S) T = c • lpKronOp S T := by
  ext1 f
  simp only [lpKronOp_apply, HilbertTensor.mapL_smul_left, smul_apply, map_smul]

/-- Right scalar linearity of `lpKronOp`. -/
theorem lpKronOp_smul_right {V₁ V₂ : Type*} (c : ℂ)
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    lpKronOp S (c • T) = c • lpKronOp S T := by
  ext1 f
  simp only [lpKronOp_apply, HilbertTensor.mapL_smul_right, smul_apply, map_smul]

/-- Left and right factor embeddings `lpKronOp S 1` and `lpKronOp 1 T` commute. -/
theorem commute_lpKronOp_one {V₁ V₂ : Type*}
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    Commute (lpKronOp S 1) (lpKronOp 1 T) := by
  dsimp [Commute, SemiconjBy]
  rw [← lpKronOp_mul, ← lpKronOp_mul, mul_one, one_mul, one_mul, mul_one]

/-- Action of `lpKronOp S T` on a scaled indicator basis vector $\delta_{(v_1, v_2)}$. -/
@[simp] theorem lpKronOp_single {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2)
    (v₁ : V₁) (v₂ : V₂) (a : ℂ) :
    lpKronOp S T (lp.single 2 (v₁, v₂) a) =
      a • HilbertTensor.lpTwoEquiv
        (HilbertTensor.tmul ℂ (S (lp.single 2 v₁ 1)) (T (lp.single 2 v₂ 1))) := by
  rw [lpKronOp_apply, HilbertTensor.lpTwoEquiv_symm_single, map_smul, HilbertTensor.mapL_tmul,
    map_smul]

/-- Pointwise evaluation of `lpKronOp S T` on the unit basis vector $\delta_{(v_1, v_2)}$. -/
theorem lpKronOp_single_one_apply {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    (lpKronOp S T (lp.single 2 (v₁, v₂) 1)) (u₁, u₂) =
      S (lp.single 2 v₁ 1) u₁ * T (lp.single 2 v₂ 1) u₂ := by
  rw [lpKronOp_single, one_smul, HilbertTensor.lpTwoEquiv_tmul]

/-- Tensor matrix-entry factorization for `lpKronOp S T` on standard basis vectors
$\delta_{(u_1, u_2)}$ and $\delta_{(v_1, v_2)}$. -/
theorem inner_single_lpKronOp_single {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    ⟪lp.single 2 (u₁, u₂) (1 : ℂ), lpKronOp S T (lp.single 2 (v₁, v₂) (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 u₁ (1 : ℂ), S (lp.single 2 v₁ (1 : ℂ))⟫_ℂ *
        ⟪lp.single 2 u₂ (1 : ℂ), T (lp.single 2 v₂ (1 : ℂ))⟫_ℂ := by
  rw [lp.inner_single_left, lp.inner_single_left, lp.inner_single_left,
    lpKronOp_single_one_apply]
  simp only [RCLike.inner_apply, map_one, mul_one]

private theorem conjStarAlgEquiv_continuous {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) : Continuous e.conjStarAlgEquiv := by
  let ΦL : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂) :=
    { toFun := e.conjStarAlgEquiv
      map_add' := map_add e.conjStarAlgEquiv
      map_smul' := map_smul e.conjStarAlgEquiv }
  have he : ‖(e : H₁ →L[ℂ] H₂)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖e v‖ ≤ 1 * ‖v‖; rw [e.norm_map, one_mul]
  have hes : ‖(e.symm : H₂ →L[ℂ] H₁)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖e.symm v‖ ≤ 1 * ‖v‖; rw [e.symm.norm_map, one_mul]
  refine Continuous.congr (ΦL.mkContinuous 1 fun A ↦ ?_).continuous fun _ ↦ rfl
  change ‖e.conjStarAlgEquiv A‖ ≤ 1 * ‖A‖
  rw [e.conjStarAlgEquiv_apply, one_mul]
  calc ‖(e : H₁ →L[ℂ] H₂) ∘L A ∘L (e.symm : H₂ →L[ℂ] H₁)‖
      ≤ ‖(e : H₁ →L[ℂ] H₂)‖ * ‖A ∘L (e.symm : H₂ →L[ℂ] H₁)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * ‖(e.symm : H₂ →L[ℂ] H₁)‖) :=
        mul_le_mul he (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖A‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hes (norm_nonneg _)) zero_le_one
    _ = ‖A‖ := by ring

/-- Abstract Hilbert-tensor exponential factorization:
$$\exp\bigl(z (S \mathbin{\widehat{\otimes}} I + I \mathbin{\widehat{\otimes}} T)\bigr) =
\exp(z S) \mathbin{\widehat{\otimes}} \exp(z T).$$ -/
theorem exp_smul_mapL_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (z : ℂ) (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) :
    NormedSpace.exp (z • (HilbertTensor.mapL S 1 + HilbertTensor.mapL 1 T)) =
      HilbertTensor.mapL (NormedSpace.exp (z • S)) (NormedSpace.exp (z • T)) := by
  have : NormedAlgebra ℚ (H₁ →L[ℂ] H₁) := RestrictScalars.normedAlgebra ℚ ℂ _
  have : NormedAlgebra ℚ (H₂ →L[ℂ] H₂) := RestrictScalars.normedAlgebra ℚ ℂ _
  have : NormedAlgebra ℚ (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  have hcomm : Commute (HilbertTensor.mapL S (1 : H₂ →L[ℂ] H₂))
      (HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) T) := by
    dsimp [Commute, SemiconjBy]
    rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul, one_mul, mul_one]
  rw [exp_smul_add_of_commute z hcomm]
  have hid1 : ContinuousLinearMap.id ℂ H₁ = 1 := rfl
  have hid2 : ContinuousLinearMap.id ℂ H₂ = 1 := rfl
  have hfL : Continuous (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂) := by
    let fL : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
      { toFun := HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂
        map_add' := map_add (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂)
        map_smul' := map_smul (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂) }
    have h1 : ‖(1 : H₂ →L[ℂ] H₂)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    refine Continuous.congr (fL.mkContinuous 1 fun A ↦ ?_).continuous fun _ ↦ rfl
    change ‖HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂ A‖ ≤ 1 * ‖A‖
    rw [HilbertTensor.includeLeftStarAlgHom_apply, hid2, one_mul]
    exact (HilbertTensor.norm_mapL_le A 1).trans
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg A)).trans_eq (mul_one _))
  have hfR : Continuous (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂) := by
    let fR : (H₂ →L[ℂ] H₂) →ₗ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
      { toFun := HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂
        map_add' := map_add (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂)
        map_smul' := map_smul (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂) }
    have h1 : ‖(1 : H₁ →L[ℂ] H₁)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    refine Continuous.congr (fR.mkContinuous 1 fun B ↦ ?_).continuous fun _ ↦ rfl
    change ‖HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂ B‖ ≤ 1 * ‖B‖
    rw [HilbertTensor.includeRightStarAlgHom_apply, hid1, one_mul]
    exact (HilbertTensor.norm_mapL_le 1 B).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg B)).trans_eq (one_mul _))
  have hexpL : NormedSpace.exp (z • HilbertTensor.mapL S (1 : H₂ →L[ℂ] H₂)) =
      HilbertTensor.mapL (NormedSpace.exp (z • S)) (1 : H₂ →L[ℂ] H₂) := by
    have hm := NormedSpace.map_exp (HilbertTensor.includeLeftStarAlgHom ℂ H₁ H₂) hfL (z • S)
    rw [HilbertTensor.includeLeftStarAlgHom_apply, HilbertTensor.includeLeftStarAlgHom_apply,
      hid2, HilbertTensor.mapL_smul_left] at hm
    exact hm.symm
  have hexpR : NormedSpace.exp (z • HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) T) =
      HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) (NormedSpace.exp (z • T)) := by
    have hm := NormedSpace.map_exp (HilbertTensor.includeRightStarAlgHom ℂ H₁ H₂) hfR (z • T)
    rw [HilbertTensor.includeRightStarAlgHom_apply, HilbertTensor.includeRightStarAlgHom_apply,
      hid1, HilbertTensor.mapL_smul_right] at hm
    exact hm.symm
  rw [hexpL, hexpR, ← HilbertTensor.mapL_mul, mul_one, one_mul]

/-- $\ell^2$-tensor exponential factorization:
$$\exp\bigl(z (S \otimes I + I \otimes T)\bigr) = \exp(z S) \otimes \exp(z T).$$ -/
theorem exp_smul_lpKronOp_add {V₁ V₂ : Type*} (z : ℂ)
    (S : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2)
    (T : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) :
    NormedSpace.exp (z • (lpKronOp S 1 + lpKronOp 1 T)) =
      lpKronOp (NormedSpace.exp (z • S)) (NormedSpace.exp (z • T)) := by
  let U : HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2) (lp (fun _ : V₂ ↦ ℂ) 2) ≃ₗᵢ[ℂ]
      lp (fun _ : V₁ × V₂ ↦ ℂ) 2 := HilbertTensor.lpTwoEquiv
  have : NormedAlgebra ℚ (HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2)
      (lp (fun _ : V₂ ↦ ℂ) 2) →L[ℂ]
      HilbertTensor ℂ (lp (fun _ : V₁ ↦ ℂ) 2) (lp (fun _ : V₂ ↦ ℂ) 2)) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  have : NormedAlgebra ℚ (lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  have hm := NormedSpace.map_exp U.conjStarAlgEquiv (conjStarAlgEquiv_continuous U)
    (z • (HilbertTensor.mapL S (1 : lp (fun _ : V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₂ ↦ ℂ) 2) +
      HilbertTensor.mapL (1 : lp (fun _ : V₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ ↦ ℂ) 2) T))
  have hconj : ∀ A B, U.conjStarAlgEquiv (HilbertTensor.mapL A B) = lpKronOp A B :=
    fun _ _ ↦ by
      ext1 f
      simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, lpKronOp_apply]
      rfl
  rw [exp_smul_mapL_add, hconj, map_smul, map_add, hconj, hconj] at hm
  exact hm.symm

end LpKronOp

/-! ### 3. Lemma 6.5 on Regular Serre Graphs and Simple Graphs -/

section Lemma65

universe u₁ v₁ u₂ v₂

private theorem adjOp_single_one_apply {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u v : Γ.V) :
    (adjOp Γ hReg (lp.single 2 v (1 : ℂ))) u = adjMatrix Γ u v := by
  rw [adjOp_apply]
  have hzero : ∀ w : Γ.V, w ≠ v →
      adjMatrix Γ u w * (lp.single (E := fun _ : Γ.V ↦ ℂ) 2 v (1 : ℂ)) w = 0 :=
    fun w hw ↦ by simp only [lp.single_apply, Pi.single_eq_of_ne hw, mul_zero]
  rw [tsum_eq_single v hzero, lp.single_apply, Pi.single_eq_same, mul_one]

/-- Adjacency operator decomposition $A_{G_1 \square G_2} = A_{G_1} \otimes I + I \otimes A_{G_2}$
on $\ell^2(V_1 \times V_2, \mathbb{C})$ for general regular Serre graphs. -/
theorem adjOp_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {q₁ q₂ : ℕ} (hReg₁ : IsRegular Γ₁ (q₁ + 1)) (hReg₂ : IsRegular Γ₂ (q₂ + 1))
    (hRegProd : IsRegular (serreBoxProd Γ₁ Γ₂) ((q₁ + q₂ + 1) + 1)) :
    adjOp (serreBoxProd Γ₁ Γ₂) hRegProd =
      lpKronOp (adjOp Γ₁ hReg₁) 1 + lpKronOp 1 (adjOp Γ₂ hReg₂) := by
  let _ : DecidableEq Γ₁.V := Classical.decEq _
  let _ : DecidableEq Γ₂.V := Classical.decEq _
  let A : lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 :=
    adjOp (serreBoxProd Γ₁ Γ₂) hRegProd
  change A = lpKronOp (adjOp Γ₁ hReg₁) 1 + lpKronOp 1 (adjOp Γ₂ hReg₂)
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun ⟨v₁, v₂⟩ ↦ ?_
  refine ContinuousLinearMap.ext_ring ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rw [add_apply]
  ext ⟨u₁, u₂⟩
  have hadjP : (A (lp.single 2 (v₁, v₂) (1 : ℂ))) (u₁, u₂) =
      adjMatrix (serreBoxProd Γ₁ Γ₂) (u₁, u₂) (v₁, v₂) := by
    change (adjOp (serreBoxProd Γ₁ Γ₂) hRegProd
        (@lp.single (serreBoxProd Γ₁ Γ₂).V (fun _ ↦ ℂ) _
          (instDecidableEqProd) 2 (v₁, v₂) (1 : ℂ))) (u₁, u₂) = _
    exact @adjOp_single_one_apply (serreBoxProd Γ₁ Γ₂) instDecidableEqProd _
      hRegProd (u₁, u₂) (v₁, v₂)
  rw [lp.coeFn_add, Pi.add_apply, hadjP,
    lpKronOp_single_one_apply, lpKronOp_single_one_apply,
    adjOp_single_one_apply hReg₁ u₁ v₁, adjOp_single_one_apply hReg₂ u₂ v₂]
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    lp.single_apply, Pi.single_apply]
  exact adjMatrix_serreBoxProd hReg₁.isLocallyFinite hReg₂.isLocallyFinite u₁ v₁ u₂ v₂

/-- Combinatorial Laplacian decomposition
$\Delta_{G_1 \square G_2} = \Delta_{G_1} \otimes I + I \otimes \Delta_{G_2}$
on $\ell^2(V_1 \times V_2, \mathbb{C})$ for general regular Serre graphs. -/
theorem laplacianOp_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {q₁ q₂ : ℕ} (hReg₁ : IsRegular Γ₁ (q₁ + 1)) (hReg₂ : IsRegular Γ₂ (q₂ + 1))
    (hRegProd : IsRegular (serreBoxProd Γ₁ Γ₂) ((q₁ + q₂ + 1) + 1)) :
    laplacianOp (serreBoxProd Γ₁ Γ₂) hRegProd =
      lpKronOp (laplacianOp Γ₁ hReg₁) 1 + lpKronOp 1 (laplacianOp Γ₂ hReg₂) := by
  rw [laplacianOp_def (serreBoxProd Γ₁ Γ₂) hRegProd, laplacianOp_def, laplacianOp_def]
  let A : lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 :=
    adjOp (serreBoxProd Γ₁ Γ₂) hRegProd
  have hadj : A = lpKronOp (adjOp Γ₁ hReg₁) 1 + lpKronOp 1 (adjOp Γ₂ hReg₂) :=
    adjOp_serreBoxProd hReg₁ hReg₂ hRegProd
  change (((q₁ + q₂ + 1 : ℕ) : ℂ) + 1) •
      (1 : lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2) - A =
    lpKronOp (((q₁ : ℂ) + 1) • 1 - adjOp Γ₁ hReg₁) 1 +
      lpKronOp 1 (((q₂ : ℂ) + 1) • 1 - adjOp Γ₂ hReg₂)
  rw [hadj, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    ← neg_one_smul ℂ (adjOp Γ₁ hReg₁), ← neg_one_smul ℂ (adjOp Γ₂ hReg₂),
    lpKronOp_add_left, lpKronOp_add_right, lpKronOp_smul_left, lpKronOp_smul_right,
    lpKronOp_one_one, neg_add, lpKronOp_smul_left, lpKronOp_smul_right,
    show (((q₁ + q₂ + 1 : ℕ) : ℂ) + 1) = ((q₁ : ℂ) + 1) + ((q₂ : ℂ) + 1) by push_cast; ring,
    add_smul]
  simp only [neg_one_smul]
  abel

/-- **Lemma 6.5 (`\label{graphprod}`, adjacency exponential factorization)**:
$$\exp(z A_{G_1 \square G_2}) = \exp(z A_{G_1}) \otimes \exp(z A_{G_2}).$$ -/
theorem exp_smul_adjOp_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {q₁ q₂ : ℕ} (hReg₁ : IsRegular Γ₁ (q₁ + 1)) (hReg₂ : IsRegular Γ₂ (q₂ + 1))
    (hRegProd : IsRegular (serreBoxProd Γ₁ Γ₂) ((q₁ + q₂ + 1) + 1)) (z : ℂ) :
    NormedSpace.exp (z • adjOp (serreBoxProd Γ₁ Γ₂) hRegProd) =
      lpKronOp (NormedSpace.exp (z • adjOp Γ₁ hReg₁))
        (NormedSpace.exp (z • adjOp Γ₂ hReg₂)) := by
  let A : lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 :=
    adjOp (serreBoxProd Γ₁ Γ₂) hRegProd
  change NormedSpace.exp (z • A) = _
  have hA : A = lpKronOp (adjOp Γ₁ hReg₁) 1 + lpKronOp 1 (adjOp Γ₂ hReg₂) :=
    adjOp_serreBoxProd hReg₁ hReg₂ hRegProd
  rw [hA, exp_smul_lpKronOp_add]

/-- **Lemma 6.5 (`\label{graphprod}`, Laplacian exponential factorization)**:
$$\exp(z \Delta_{G_1 \square G_2}) = \exp(z \Delta_{G_1}) \otimes \exp(z \Delta_{G_2}).$$ -/
theorem exp_smul_laplacianOp_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {q₁ q₂ : ℕ} (hReg₁ : IsRegular Γ₁ (q₁ + 1)) (hReg₂ : IsRegular Γ₂ (q₂ + 1))
    (hRegProd : IsRegular (serreBoxProd Γ₁ Γ₂) ((q₁ + q₂ + 1) + 1)) (z : ℂ) :
    NormedSpace.exp (z • laplacianOp (serreBoxProd Γ₁ Γ₂) hRegProd) =
      lpKronOp (NormedSpace.exp (z • laplacianOp Γ₁ hReg₁))
        (NormedSpace.exp (z • laplacianOp Γ₂ hReg₂)) := by
  let L : lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ₁.V × Γ₂.V ↦ ℂ) 2 :=
    laplacianOp (serreBoxProd Γ₁ Γ₂) hRegProd
  change NormedSpace.exp (z • L) = _
  have hL : L = lpKronOp (laplacianOp Γ₁ hReg₁) 1 + lpKronOp 1 (laplacianOp Γ₂ hReg₂) :=
    laplacianOp_serreBoxProd hReg₁ hReg₂ hRegProd
  rw [hL, exp_smul_lpKronOp_add]

/-- **Lemma 6.5 (`\label{graphprod}`, heat semigroup factorization)**:
$$\exp(-t \Delta_{G_1 \square G_2}) = \exp(-t \Delta_{G_1}) \otimes \exp(-t \Delta_{G_2}).$$ -/
theorem exp_neg_smul_laplacianOp_serreBoxProd {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {q₁ q₂ : ℕ} (hReg₁ : IsRegular Γ₁ (q₁ + 1)) (hReg₂ : IsRegular Γ₂ (q₂ + 1))
    (hRegProd : IsRegular (serreBoxProd Γ₁ Γ₂) ((q₁ + q₂ + 1) + 1)) (t : ℂ) :
    NormedSpace.exp ((-t) • laplacianOp (serreBoxProd Γ₁ Γ₂) hRegProd) =
      lpKronOp (NormedSpace.exp ((-t) • laplacianOp Γ₁ hReg₁))
        (NormedSpace.exp ((-t) • laplacianOp Γ₂ hReg₂)) :=
  exp_smul_laplacianOp_serreBoxProd hReg₁ hReg₂ hRegProd (-t)

/-- Unitary equivalence $\ell^2(\Gamma.V, \mathbb{C}) \simeq_{\ell^2} \ell^2(\Delta.V, \mathbb{C})$
induced by a Serre-graph isomorphism `φ : Γ.Iso Δ`. -/
@[expose] noncomputable def serreIsoLpEquiv {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) :
    lp (fun _ : Γ.V ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Δ.V ↦ ℂ) 2 :=
  LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ φ.equivV

/-- Pointwise action of `serreIsoLpEquiv φ` via precomposition with `φ.equivV.symm`. -/
@[simp] theorem serreIsoLpEquiv_apply {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) (f : lp (fun _ : Γ.V ↦ ℂ) 2) (w : Δ.V) :
    serreIsoLpEquiv φ f w = f (φ.equivV.symm w) := by
  exact LinearIsometryEquiv.lpCongrLeft_apply φ.equivV f w

/-- The inverse of `serreIsoLpEquiv φ` is `serreIsoLpEquiv φ.symm`. -/
@[simp] theorem serreIsoLpEquiv_symm {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) :
    (serreIsoLpEquiv φ).symm = serreIsoLpEquiv φ.symm := by
  simp only [serreIsoLpEquiv, LinearIsometryEquiv.lpCongrLeft_symm, φ.symm_equivV]

/-- Transport of an indicator basis vector under `serreIsoLpEquiv φ`. -/
@[simp] theorem serreIsoLpEquiv_single {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    [DecidableEq Γ.V] [DecidableEq Δ.V] (φ : Γ.Iso Δ) (v : Γ.V) (a : ℂ) :
    serreIsoLpEquiv φ (lp.single 2 v a) = lp.single 2 (φ.equivV v) a := by
  exact LinearIsometryEquiv.lpCongrLeft_single φ.equivV v a

/-- Regularity is invariant under Serre-graph isomorphism. -/
theorem isRegular_of_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) {d : ℕ} (hReg : IsRegular Γ d) : IsRegular Δ d := by
  intro w
  have himg : outDarts Δ w = φ.equivE '' outDarts Γ (φ.equivV.symm w) := by
    ext e
    simp only [mem_outDarts_iff, Set.mem_image]
    refine ⟨fun he ↦ ⟨φ.equivE.symm e, ?_, φ.equivE.apply_symm_apply e⟩, ?_⟩
    · rw [φ.src_equivE_symm, he]
    · rintro ⟨d₀, hd₀, rfl⟩
      rw [φ.map_src, hd₀, φ.equivV.apply_symm_apply]
  rw [himg]
  exact ⟨(hReg (φ.equivV.symm w)).1.image φ.equivE,
    (Set.ncard_image_of_injective _ φ.equivE.injective).trans (hReg.ncard_outDarts _)⟩

/-- One-step non-backtracking walk count is preserved by Serre-graph isomorphism. -/
theorem nbwCount_one_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) (u v : Γ.V) :
    nbwCount Δ 1 (φ.equivV u) (φ.equivV v) = nbwCount Γ 1 u v := by
  rw [nbwCount_one, nbwCount_one, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun e ↦ ⟨φ.equivE.symm e.1,
        ⟨(φ.src_equivE_symm e.1).trans
            ((congrArg φ.equivV.symm e.2.1).trans (φ.equivV.symm_apply_apply u)),
          (φ.tgt_equivE_symm e.1).trans
            ((congrArg φ.equivV.symm e.2.2).trans (φ.equivV.symm_apply_apply v))⟩⟩
      invFun := fun e ↦ ⟨φ.equivE e.1,
        ⟨(φ.map_src e.1).trans (congrArg φ.equivV e.2.1),
          (φ.map_tgt e.1).trans (congrArg φ.equivV e.2.2)⟩⟩
      left_inv := fun e ↦ Subtype.ext (φ.equivE.apply_symm_apply e.1)
      right_inv := fun e ↦ Subtype.ext (φ.equivE.symm_apply_apply e.1) }

/-- Adjacency kernel is preserved by Serre-graph isomorphism. -/
theorem adjMatrix_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) (u v : Γ.V) :
    adjMatrix Δ (φ.equivV u) (φ.equivV v) = adjMatrix Γ u v := by
  simpa only [adjMatrix_def, nbwMatrix_def] using congrArg (Nat.cast : ℕ → ℂ)
    (nbwCount_one_iso φ u v)

/-- Unitary transport of `adjOp` along a Serre-graph isomorphism. -/
theorem adjOp_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}} (φ : Γ.Iso Δ)
    {q : ℕ} (hΓ : IsRegular Γ (q + 1)) (hΔ : IsRegular Δ (q + 1)) :
    (serreIsoLpEquiv φ).conjStarAlgEquiv (adjOp Γ hΓ) = adjOp Δ hΔ := by
  ext g w
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, serreIsoLpEquiv_apply,
    adjOp_apply, adjOp_apply, ← Equiv.tsum_eq φ.equivV]
  refine tsum_congr fun u ↦ ?_
  rw [serreIsoLpEquiv_symm, serreIsoLpEquiv_apply, φ.symm_equivV, Equiv.symm_symm]
  congr 1
  have h1 := (adjMatrix_iso φ (φ.equivV.symm w) u).symm
  rwa [φ.equivV.apply_symm_apply w] at h1

/-- Unitary transport of `laplacianOp` along a Serre-graph isomorphism. -/
theorem laplacianOp_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}} (φ : Γ.Iso Δ)
    {q : ℕ} (hΓ : IsRegular Γ (q + 1)) (hΔ : IsRegular Δ (q + 1)) :
    (serreIsoLpEquiv φ).conjStarAlgEquiv (laplacianOp Γ hΓ) = laplacianOp Δ hΔ := by
  rw [laplacianOp_def, laplacianOp_def, map_sub, map_smul, map_one, adjOp_iso φ hΓ hΔ]

/-- Unitary transport of $\exp(z A_\Gamma)$ along a Serre-graph isomorphism. -/
theorem exp_smul_adjOp_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}} (φ : Γ.Iso Δ)
    {q : ℕ} (hΓ : IsRegular Γ (q + 1)) (hΔ : IsRegular Δ (q + 1)) (z : ℂ) :
    (serreIsoLpEquiv φ).conjStarAlgEquiv (NormedSpace.exp (z • adjOp Γ hΓ)) =
      NormedSpace.exp (z • adjOp Δ hΔ) := by
  have : NormedAlgebra ℚ (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  have : NormedAlgebra ℚ (lp (fun _ : Δ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Δ.V ↦ ℂ) 2) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  rw [NormedSpace.map_exp (serreIsoLpEquiv φ).conjStarAlgEquiv
    (conjStarAlgEquiv_continuous (serreIsoLpEquiv φ)), map_smul, adjOp_iso φ hΓ hΔ]

/-- Unitary transport of $\exp(z \Delta_\Gamma)$ along a Serre-graph isomorphism. -/
theorem exp_smul_laplacianOp_iso {Γ : SerreGraph.{u₁, v₁}} {Δ : SerreGraph.{u₂, v₂}}
    (φ : Γ.Iso Δ) {q : ℕ} (hΓ : IsRegular Γ (q + 1)) (hΔ : IsRegular Δ (q + 1)) (z : ℂ) :
    (serreIsoLpEquiv φ).conjStarAlgEquiv (NormedSpace.exp (z • laplacianOp Γ hΓ)) =
      NormedSpace.exp (z • laplacianOp Δ hΔ) := by
  have : NormedAlgebra ℚ (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  have : NormedAlgebra ℚ (lp (fun _ : Δ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Δ.V ↦ ℂ) 2) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  rw [NormedSpace.map_exp (serreIsoLpEquiv φ).conjStarAlgEquiv
    (conjStarAlgEquiv_continuous (serreIsoLpEquiv φ)), map_smul, laplacianOp_iso φ hΓ hΔ]

open _root_.SimpleGraph in
/-- The box product of a `d₁`-regular and a `d₂`-regular locally finite simple graph is
`(d₁ + d₂)`-regular. -/
theorem isRegularOfDegree_boxProd {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {d₁ d₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree d₁) (hG₂ : G₂.IsRegularOfDegree d₂) :
    (G₁ □ G₂).IsRegularOfDegree (d₁ + d₂) := by
  intro x
  rw [← (G₁ □ G₂).card_neighborFinset_eq_degree, _root_.SimpleGraph.neighborFinset_boxProd,
    Finset.card_disjUnion, Finset.card_product, Finset.card_product]
  simp only [Finset.card_singleton, mul_one, one_mul, G₁.card_neighborFinset_eq_degree,
    G₂.card_neighborFinset_eq_degree, hG₁ _, hG₂ _]

open _root_.SimpleGraph in
/-- **Lemma 6.5 (`\label{graphprod}`, adjacency exponential for `SimpleGraph.boxProd`)**:
$$\exp(z A_{G_1 \mathbin{\square} G_2}) = \exp(z A_{G_1}) \otimes \exp(z A_{G_2}).$$ -/
theorem exp_smul_adjOp_simpleGraph_boxProd {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {q₁ q₂ : ℕ}
    (hReg₁ : IsRegular G₁.toSerreGraph (q₁ + 1))
    (hReg₂ : IsRegular G₂.toSerreGraph (q₂ + 1))
    (hRegProd : IsRegular (G₁ □ G₂).toSerreGraph ((q₁ + q₂ + 1) + 1)) (z : ℂ) :
    NormedSpace.exp (z • adjOp (G₁ □ G₂).toSerreGraph hRegProd) =
      lpKronOp (NormedSpace.exp (z • adjOp G₁.toSerreGraph hReg₁))
        (NormedSpace.exp (z • adjOp G₂.toSerreGraph hReg₂)) := by
  let φ := simpleGraph_boxProd_toSerreGraph_iso G₁ G₂
  have hRegBox : IsRegular (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph) ((q₁ + q₂ + 1) + 1) :=
    isRegular_serreBoxProd_add hReg₁ hReg₂
  let U : lp (fun _ : V₁ × V₂ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
    serreIsoLpEquiv φ.symm
  let A : lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
    NormedSpace.exp (z • adjOp (G₁ □ G₂).toSerreGraph hRegProd)
  let B : lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
    NormedSpace.exp (z • adjOp (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph) hRegBox)
  have hB : B = lpKronOp (NormedSpace.exp (z • adjOp G₁.toSerreGraph hReg₁))
      (NormedSpace.exp (z • adjOp G₂.toSerreGraph hReg₂)) :=
    exp_smul_adjOp_serreBoxProd hReg₁ hReg₂ hRegBox z
  have hiso : U.conjStarAlgEquiv B = A := exp_smul_adjOp_iso φ.symm hRegBox hRegProd z
  have hrefl : U = LinearIsometryEquiv.refl ℂ (lp (fun _ : V₁ × V₂ ↦ ℂ) 2) := by
    ext f u
    let u' : (G₁ □ G₂).toSerreGraph.V := u
    have happ : (U f) u = f (φ.symm.equivV.symm u' : V₁ × V₂) :=
      serreIsoLpEquiv_apply φ.symm f u'
    have hu : (φ.symm.equivV.symm u' : V₁ × V₂) = u := by
      rw [φ.symm_equivV, Equiv.symm_symm, simpleGraph_boxProd_toSerreGraph_iso_equivV]
      rfl
    rw [happ, hu]
    rfl
  rw [hrefl, LinearIsometryEquiv.conjStarAlgEquiv_refl] at hiso
  exact hiso.symm.trans hB

open _root_.SimpleGraph in
/-- **Lemma 6.5 (`\label{graphprod}`, Laplacian exponential for `SimpleGraph.boxProd`)**:
$$\exp(z \Delta_{G_1 \mathbin{\square} G_2}) =
  \exp(z \Delta_{G_1}) \otimes \exp(z \Delta_{G_2}).$$ -/
theorem exp_smul_laplacianOp_simpleGraph_boxProd {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {q₁ q₂ : ℕ}
    (hReg₁ : IsRegular G₁.toSerreGraph (q₁ + 1))
    (hReg₂ : IsRegular G₂.toSerreGraph (q₂ + 1))
    (hRegProd : IsRegular (G₁ □ G₂).toSerreGraph ((q₁ + q₂ + 1) + 1)) (z : ℂ) :
    NormedSpace.exp (z • laplacianOp (G₁ □ G₂).toSerreGraph hRegProd) =
      lpKronOp (NormedSpace.exp (z • laplacianOp G₁.toSerreGraph hReg₁))
        (NormedSpace.exp (z • laplacianOp G₂.toSerreGraph hReg₂)) := by
  let φ := simpleGraph_boxProd_toSerreGraph_iso G₁ G₂
  have hRegBox : IsRegular (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph) ((q₁ + q₂ + 1) + 1) :=
    isRegular_serreBoxProd_add hReg₁ hReg₂
  let U : lp (fun _ : V₁ × V₂ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
    serreIsoLpEquiv φ.symm
  let A : lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
    NormedSpace.exp (z • laplacianOp (G₁ □ G₂).toSerreGraph hRegProd)
  let B : lp (fun _ : V₁ × V₂ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V₁ × V₂ ↦ ℂ) 2 :=
    NormedSpace.exp (z • laplacianOp (serreBoxProd G₁.toSerreGraph G₂.toSerreGraph) hRegBox)
  have hB : B = lpKronOp (NormedSpace.exp (z • laplacianOp G₁.toSerreGraph hReg₁))
      (NormedSpace.exp (z • laplacianOp G₂.toSerreGraph hReg₂)) :=
    exp_smul_laplacianOp_serreBoxProd hReg₁ hReg₂ hRegBox z
  have hiso : U.conjStarAlgEquiv B = A := exp_smul_laplacianOp_iso φ.symm hRegBox hRegProd z
  have hrefl : U = LinearIsometryEquiv.refl ℂ (lp (fun _ : V₁ × V₂ ↦ ℂ) 2) := by
    ext f u
    let u' : (G₁ □ G₂).toSerreGraph.V := u
    have happ : (U f) u = f (φ.symm.equivV.symm u' : V₁ × V₂) :=
      serreIsoLpEquiv_apply φ.symm f u'
    have hu : (φ.symm.equivV.symm u' : V₁ × V₂) = u := by
      rw [φ.symm_equivV, Equiv.symm_symm, simpleGraph_boxProd_toSerreGraph_iso_equivV]
      rfl
    rw [happ, hu]
    rfl
  rw [hrefl, LinearIsometryEquiv.conjStarAlgEquiv_refl] at hiso
  exact hiso.symm.trans hB

open _root_.SimpleGraph in
/-- Heat semigroup specialization of `exp_smul_laplacianOp_simpleGraph_boxProd` at `z = -t`. -/
theorem exp_neg_smul_laplacianOp_simpleGraph_boxProd {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {q₁ q₂ : ℕ}
    (hReg₁ : IsRegular G₁.toSerreGraph (q₁ + 1))
    (hReg₂ : IsRegular G₂.toSerreGraph (q₂ + 1))
    (hRegProd : IsRegular (G₁ □ G₂).toSerreGraph ((q₁ + q₂ + 1) + 1)) (t : ℂ) :
    NormedSpace.exp ((-t) • laplacianOp (G₁ □ G₂).toSerreGraph hRegProd) =
      lpKronOp (NormedSpace.exp ((-t) • laplacianOp G₁.toSerreGraph hReg₁))
        (NormedSpace.exp ((-t) • laplacianOp G₂.toSerreGraph hReg₂)) :=
  exp_smul_laplacianOp_simpleGraph_boxProd hReg₁ hReg₂ hRegProd (-t)

end Lemma65

/-! ### 4. Application to Grid Lattices $L^D$ and Infinite-Graph Non-Vacuity -/

section LatticeDecomposition

private theorem fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

private def latticeVEquiv (D : ℕ) :
    (Fin (D + 1) → ℤ) ≃ (Fin 1 → ℤ) × (Fin D → ℤ) where
  toFun m := (fun _ ↦ m 0, Fin.tail m)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv m := Fin.cons_self_tail m
  right_inv := fun ⟨x, y⟩ ↦ by
    dsimp only
    exact Prod.ext (funext fun i ↦ by rw [fin1_eq_zero i, Fin.cons_zero])
      (by dsimp only; exact Fin.tail_cons _ _)

private def latticeEEquiv (D : ℕ) :
    (Fin (D + 1) → ℤ) × (Fin (D + 1) × Bool) ≃
      (((Fin 1 → ℤ) × (Fin 1 × Bool)) × (Fin D → ℤ)) ⊕
        ((Fin 1 → ℤ) × ((Fin D → ℤ) × (Fin D × Bool))) where
  toFun := fun ⟨m, l, b⟩ ↦
    Fin.cases (Sum.inl ((fun _ ↦ m 0, (0, b)), Fin.tail m))
      (fun i ↦ Sum.inr (fun _ ↦ m 0, (Fin.tail m, (i, b)))) l
  invFun := fun
    | Sum.inl ((x, (_, b)), y) => (Fin.cons (x 0) y, (0, b))
    | Sum.inr (x, (y, (i, b))) => (Fin.cons (x 0) y, (i.succ, b))
  left_inv := fun ⟨m, l, b⟩ ↦ by
    cases l using Fin.cases with
    | zero => exact Prod.ext (Fin.cons_self_tail m) rfl
    | succ i => exact Prod.ext (Fin.cons_self_tail m) rfl
  right_inv := by
    rintro (⟨⟨x, j, b⟩, y⟩ | ⟨x, y, i, b⟩)
    · dsimp only
      refine congrArg Sum.inl (Prod.ext (Prod.ext ?_ ?_) (by dsimp only; exact Fin.tail_cons _ _))
      · funext k; rw [fin1_eq_zero k, Fin.cons_zero]
      · exact Prod.ext (fin1_eq_zero j).symm rfl
    · dsimp only
      refine congrArg Sum.inr (Prod.ext ?_ (Prod.ext (by dsimp only; exact Fin.tail_cons _ _) rfl))
      funext k; rw [fin1_eq_zero k, Fin.cons_zero]

/-- Canonical Serre-graph isomorphism $L^{D + 1} \cong L^1 \mathbin{\square} L^D$ splitting off
the zeroth coordinate. -/
def latticeGraph_succ_iso_serreBoxProd (D : ℕ) :
    (latticeGraph (D + 1)).Iso (serreBoxProd (latticeGraph 1) (latticeGraph D)) where
  equivV := latticeVEquiv D
  equivE := latticeEEquiv D
  map_src := fun ⟨m, l, b⟩ ↦ by
    dsimp only [latticeVEquiv, latticeEEquiv, Equiv.coe_fn_mk]
    cases l using Fin.cases <;> rfl
  map_rev := fun ⟨m, l, b⟩ ↦ by
    dsimp only [latticeEEquiv, Equiv.coe_fn_mk]
    cases l using Fin.cases with
    | zero =>
      refine congrArg Sum.inl (Prod.ext (Prod.ext (funext fun k ↦ ?_) rfl) ?_)
      · rw [fin1_eq_zero k]
        change Function.update m 0 (m 0 + if b then 1 else -1) 0 =
          Function.update (fun _ : Fin 1 ↦ m 0) 0
            ((fun _ : Fin 1 ↦ m 0) 0 + if b then 1 else -1) 0
        simp only [Function.update_self]
      · funext k
        change Function.update m 0 (m 0 + if b then 1 else -1) k.succ = Fin.tail m k
        rw [Function.update_of_ne (Fin.succ_ne_zero k)]
        rfl
    | succ i =>
      refine congrArg Sum.inr (Prod.ext (funext fun _ ↦ ?_) (Prod.ext ?_ rfl))
      · change Function.update m i.succ (m i.succ + if b then 1 else -1) 0 = m 0
        exact Function.update_of_ne (Fin.succ_ne_zero i).symm _ m
      · funext k
        change Function.update m i.succ (m i.succ + if b then 1 else -1) k.succ =
          Function.update (Fin.tail m) i (Fin.tail m i + if b then 1 else -1) k
        rcases eq_or_ne k i with rfl | hk
        · simp only [Function.update_self]; rfl
        · simp only [Function.update_of_ne hk,
            Function.update_of_ne (fun h ↦ hk (Fin.succ_inj.mp h))]
          rfl

/-- Forward vertex map of `latticeGraph_succ_iso_serreBoxProd D`. -/
theorem latticeGraph_succ_iso_serreBoxProd_equivV_apply (D : ℕ) (m : Fin (D + 1) → ℤ) :
    (latticeGraph_succ_iso_serreBoxProd D).equivV m = (fun _ ↦ m 0, Fin.tail m) := by rfl

/-- Inverse vertex map of `latticeGraph_succ_iso_serreBoxProd D`. -/
theorem latticeGraph_succ_iso_serreBoxProd_equivV_symm_apply (D : ℕ)
    (x : Fin 1 → ℤ) (y : Fin D → ℤ) :
    (latticeGraph_succ_iso_serreBoxProd D).equivV.symm (x, y) = Fin.cons (x 0) y := by rfl

private theorem laplacianOp_congr_reg {Γ : SerreGraph} {q₁ q₂ : ℕ}
    (h₁ : IsRegular Γ (q₁ + 1)) (h₂ : IsRegular Γ (q₂ + 1)) (hq : q₁ = q₂) :
    laplacianOp Γ h₁ = laplacianOp Γ h₂ := by
  subst hq; rfl

/-- Heat-kernel factorization across $L^{D + 1} \cong L^1 \mathbin{\square} L^D$ via
`exp_neg_smul_laplacianOp_serreBoxProd` and `latticeGraph_succ_iso_serreBoxProd`. -/
theorem inner_single_exp_neg_smul_laplacianOp_latticeGraph_succ_eq_mul {D : ℕ} (hD : 1 ≤ D)
    (t : ℂ) (m n : Fin (D + 1) → ℤ) :
    ⟪(lp.single 2 m (1 : ℂ) : lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2),
      NormedSpace.exp ((-t) • laplacianOp (latticeGraph (D + 1))
        (isRegular_latticeGraph_pred (D := D + 1) (by omega)))
        (lp.single 2 n (1 : ℂ) : lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2)⟫_ℂ =
      ⟪(lp.single 2 (fun _ : Fin 1 ↦ m 0) (1 : ℂ) : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2),
        NormedSpace.exp ((-t) • laplacianOp (latticeGraph 1)
          (isRegular_latticeGraph_pred (D := 1) le_rfl))
          (lp.single 2 (fun _ : Fin 1 ↦ n 0) (1 : ℂ) : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)⟫_ℂ *
      ⟪(lp.single 2 (Fin.tail m) (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2),
        NormedSpace.exp ((-t) • laplacianOp (latticeGraph D)
          (isRegular_latticeGraph_pred hD))
          (lp.single 2 (Fin.tail n) (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)⟫_ℂ := by
  let φ := latticeGraph_succ_iso_serreBoxProd D
  let hReg1 := isRegular_latticeGraph_pred (D := 1) le_rfl
  let hRegD := isRegular_latticeGraph_pred hD
  let hRegSucc := isRegular_latticeGraph_pred (D := D + 1) (by omega)
  let hRegBox : IsRegular (serreBoxProd (latticeGraph 1) (latticeGraph D))
      (((2 * 1 - 1) + (2 * D - 1) + 1) + 1) :=
    isRegular_serreBoxProd_add hReg1 hRegD
  have hq : 2 * (D + 1) - 1 = (2 * 1 - 1) + (2 * D - 1) + 1 := by omega
  have hRegSucc' : IsRegular (latticeGraph (D + 1))
      (((2 * 1 - 1) + (2 * D - 1) + 1) + 1) := by
    rw [← hq]; exact hRegSucc
  have hlap := laplacianOp_congr_reg hRegSucc hRegSucc' hq
  let U : lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      lp (fun _ : (Fin 1 → ℤ) × (Fin D → ℤ) ↦ ℂ) 2 :=
    serreIsoLpEquiv φ
  let S : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 :=
    NormedSpace.exp ((-t) • laplacianOp (latticeGraph 1) hReg1)
  let T : lp (fun _ : Fin D → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin D → ℤ ↦ ℂ) 2 :=
    NormedSpace.exp ((-t) • laplacianOp (latticeGraph D) hRegD)
  let x₀ : lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2 := lp.single 2 m (1 : ℂ)
  let y₀ : lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
  let A : lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin (D + 1) → ℤ ↦ ℂ) 2 :=
    NormedSpace.exp ((-t) • laplacianOp (latticeGraph (D + 1)) hRegSucc)
  have hx : U x₀ = lp.single 2 (fun _ : Fin 1 ↦ m 0, Fin.tail m) (1 : ℂ) := by
    ext ⟨a, b⟩
    let p : (serreBoxProd (latticeGraph 1) (latticeGraph D)).V := (a, b)
    let k : Fin (D + 1) → ℤ := φ.equivV.symm p
    have happ : (U x₀) (a, b) = x₀ k := serreIsoLpEquiv_apply φ x₀ p
    rw [happ]
    dsimp only [x₀]
    rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    have hiff : k = m ↔ (a, b) = (fun _ : Fin 1 ↦ m 0, Fin.tail m) := by
      let m' : (latticeGraph (D + 1)).V := m
      have h1 : φ.equivV.symm p = m' ↔ p = φ.equivV m' := Equiv.symm_apply_eq φ.equivV
      change φ.equivV.symm p = m' ↔ _
      refine h1.trans ?_
      change p = (φ.equivV m : (serreBoxProd (latticeGraph 1) (latticeGraph D)).V) ↔ _
      rw [latticeGraph_succ_iso_serreBoxProd_equivV_apply]
      rfl
    simp only [hiff]
  have hy : U y₀ = lp.single 2 (fun _ : Fin 1 ↦ n 0, Fin.tail n) (1 : ℂ) := by
    ext ⟨a, b⟩
    let p : (serreBoxProd (latticeGraph 1) (latticeGraph D)).V := (a, b)
    let k : Fin (D + 1) → ℤ := φ.equivV.symm p
    have happ : (U y₀) (a, b) = y₀ k := serreIsoLpEquiv_apply φ y₀ p
    rw [happ]
    dsimp only [y₀]
    rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    have hiff : k = n ↔ (a, b) = (fun _ : Fin 1 ↦ n 0, Fin.tail n) := by
      let n' : (latticeGraph (D + 1)).V := n
      have h1 : φ.equivV.symm p = n' ↔ p = φ.equivV n' := Equiv.symm_apply_eq φ.equivV
      change φ.equivV.symm p = n' ↔ _
      refine h1.trans ?_
      change p = (φ.equivV n : (serreBoxProd (latticeGraph 1) (latticeGraph D)).V) ↔ _
      rw [latticeGraph_succ_iso_serreBoxProd_equivV_apply]
      rfl
    simp only [hiff]
  have hconj : U.conjStarAlgEquiv A = lpKronOp S T := by
    have hU : U.conjStarAlgEquiv A =
        NormedSpace.exp
          ((-t) • laplacianOp (serreBoxProd (latticeGraph 1) (latticeGraph D)) hRegBox) := by
      have hexp := exp_smul_laplacianOp_iso φ hRegSucc' hRegBox (-t)
      rw [← hlap] at hexp
      exact hexp
    exact hU.trans (exp_neg_smul_laplacianOp_serreBoxProd hReg1 hRegD hRegBox t)
  calc ⟪x₀, A y₀⟫_ℂ
      = ⟪U x₀, U (A y₀)⟫_ℂ := (U.inner_map_map x₀ (A y₀)).symm
    _ = ⟪U x₀, U.conjStarAlgEquiv A (U y₀)⟫_ℂ := by
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
    _ = ⟪lp.single 2 (fun _ : Fin 1 ↦ m 0, Fin.tail m) (1 : ℂ),
          lpKronOp S T (lp.single 2 (fun _ : Fin 1 ↦ n 0, Fin.tail n) (1 : ℂ))⟫_ℂ := by
        rw [hx, hy, hconj]
    _ = _ := inner_single_lpKronOp_single S T (fun _ ↦ m 0) (fun _ ↦ n 0)
          (Fin.tail m) (Fin.tail n)

/-- Non-vacuity witness instantiating `exp_smul_adjOp_serreBoxProd` and
`exp_smul_laplacianOp_serreBoxProd` on the infinite `4`-regular product graph
`serreBoxProd (latticeGraph 1) (latticeGraph 1)` at `z = 1`. -/
theorem exists_infinite_serreBoxProd_exp_factorization :
    ∃ (hReg1 : IsRegular (latticeGraph 1) (1 + 1))
      (hRegProd : IsRegular (serreBoxProd (latticeGraph 1) (latticeGraph 1)) (3 + 1)),
      Infinite (serreBoxProd (latticeGraph 1) (latticeGraph 1)).V ∧
      NormedSpace.exp ((1 : ℂ) •
          adjOp (serreBoxProd (latticeGraph 1) (latticeGraph 1)) hRegProd) =
        lpKronOp (NormedSpace.exp ((1 : ℂ) • adjOp (latticeGraph 1) hReg1))
          (NormedSpace.exp ((1 : ℂ) • adjOp (latticeGraph 1) hReg1)) ∧
      NormedSpace.exp ((1 : ℂ) •
          laplacianOp (serreBoxProd (latticeGraph 1) (latticeGraph 1)) hRegProd) =
        lpKronOp (NormedSpace.exp ((1 : ℂ) • laplacianOp (latticeGraph 1) hReg1))
          (NormedSpace.exp ((1 : ℂ) • laplacianOp (latticeGraph 1) hReg1)) := by
  let hReg1 : IsRegular (latticeGraph 1) (1 + 1) :=
    isRegular_latticeGraph_pred (D := 1) le_rfl
  let hRegProd : IsRegular (serreBoxProd (latticeGraph 1) (latticeGraph 1)) (3 + 1) :=
    isRegular_serreBoxProd_add hReg1 hReg1
  refine ⟨hReg1, hRegProd, ?_, exp_smul_adjOp_serreBoxProd hReg1 hReg1 hRegProd 1,
    exp_smul_laplacianOp_serreBoxProd hReg1 hReg1 hRegProd 1⟩
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := Fintype.ofFinite (serreBoxProd (latticeGraph 1) (latticeGraph 1)).V
  set N := Fintype.card (serreBoxProd (latticeGraph 1) (latticeGraph 1)).V
  let f : Fin (N + 1) → (serreBoxProd (latticeGraph 1) (latticeGraph 1)).V :=
    fun k ↦ ((fun _ ↦ (k.val : ℤ)), (fun _ ↦ (0 : ℤ)))
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ Fin.ext (by
    have hval : (k₁.val : ℤ) = (k₂.val : ℤ) := congrFun (congrArg Prod.fst h) 0
    exact_mod_cast hval)
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hle
  omega

end LatticeDecomposition

end Papers.arxiv_2406_17505
