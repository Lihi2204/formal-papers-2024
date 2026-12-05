module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Leblanc, Aiky Rasolomanana, Marco
   Armenta, "Hidden Activations Are Not Enough: A General Approach to Neural Network
   Predictions", arXiv:2409.13163 (v1), https://arxiv.org/abs/2409.13163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic

import Mathlib.Data.Fintype.EquivFin
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Quiver Representations of Neural Networks and Induced Matrices: Definitions

This module formalizes the foundational definitions and notation of Leblanc, Rasolomanana, and
Armenta (`arXiv:2409.13163v1`, Sections 3 and 4) on canonical quiver-representation and matrix
carriers from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms:

- hidden vertices `IsHidden` of a quiver `Q` (built on `TauCeti.Quiver.IsSource` and
  `TauCeti.Quiver.IsSink`), and finite acyclic network quivers `NetworkQuiver Q d k` with `d`
  input neurons and `k` output neurons;
- thin real quiver representations `ThinQuiverRep Q` (`TauCeti.RepSpace ℝ Q (fun _ ↦ ℝ)`), neural
  networks `NeuralNetwork arch` as pairs `(W, f)`, recursive feed-forward pre-activations
  `preActivation`, neuron activations `activation`, and the logit network function
  `networkFunction` ($\Psi(W, f) : \mathbb{R}^d \to \mathbb{R}^k$);
- the linear identity-activation network `linearNetwork`, the hidden-layer nonvanishing domain
  `ValidInput`, the knowledge map `knowledgeMap`
  ($\varphi(W, f) : \mathbb{R}^d \to \mathrm{Rep}(Q)$), path-sum tensor contraction
  `contractMatrix` ($\pi : \mathrm{Rep}(Q) \to \mathrm{Mat}_{\mathbb{R}}(k, d)$), the induced
  data-sample matrix `inducedMatrix` ($\mathrm{M}(W, f)(x)$), and the evaluation maps
  `evalRepOnes` ($\mathrm{ev}_{1_d}$) and `evalMatOnes` ($\mathrm{ev}_1$);
- morphisms `NeuralNetworkHom`, isomorphisms `NeuralNetworkIso`, and isomorphism equivalence
  `IsIsomorphic` ($(W, f) \cong (V, g)$) of neural networks over `TauCeti.QuiverRep ℝ Q`;
- the class-prediction matrix regions `decisionRegion` ($\mathcal{M}_j$) and tie locus
  `undecidedRegion` ($\mathcal{M}_0$) in `Matrix (Fin k) (Fin d) ℝ`.

## Main declarations

- `Papers.arxiv_2409_13163.IsHidden`, `Papers.arxiv_2409_13163.NetworkQuiver`
- `Papers.arxiv_2409_13163.ThinQuiverRep`, `Papers.arxiv_2409_13163.NeuralNetwork`,
  `Papers.arxiv_2409_13163.NeuralNetwork.preActivation`,
  `Papers.arxiv_2409_13163.NeuralNetwork.activation`,
  `Papers.arxiv_2409_13163.NeuralNetwork.networkFunction`
- `Papers.arxiv_2409_13163.linearNetwork`, `Papers.arxiv_2409_13163.NeuralNetwork.ValidInput`,
  `Papers.arxiv_2409_13163.NeuralNetwork.knowledgeMap`,
  `Papers.arxiv_2409_13163.pathSum`, `Papers.arxiv_2409_13163.contractMatrix`,
  `Papers.arxiv_2409_13163.NeuralNetwork.inducedMatrix`,
  `Papers.arxiv_2409_13163.evalRepOnes`, `Papers.arxiv_2409_13163.evalMatOnes`
- `Papers.arxiv_2409_13163.NeuralNetworkHom`, `Papers.arxiv_2409_13163.NeuralNetworkIso`,
  `Papers.arxiv_2409_13163.IsIsomorphic`
- `Papers.arxiv_2409_13163.decisionRegion`, `Papers.arxiv_2409_13163.undecidedRegion`

## Source correspondence

- `main.tex` (`arXiv:2409.13163v1`), Section 3 (lines 147--206)
  and Section 4 (lines 235--248).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_13163

open CategoryTheory
open scoped BigOperators Matrix

/-! ### Hidden vertices of a quiver -/

section QuiverVertices

variable {Q : Type*} [Quiver Q]

/-- A vertex `q` of a quiver `Q` is a hidden neuron if it is neither a source
(`TauCeti.Quiver.IsSource`) nor a sink (`TauCeti.Quiver.IsSink`). -/
def IsHidden (q : Q) : Prop := ¬TauCeti.Quiver.IsSource q ∧ ¬TauCeti.Quiver.IsSink q

/-- Unfolded definition of `IsHidden`. -/
@[simp]
theorem isHidden_iff (q : Q) :
    IsHidden q ↔ ¬TauCeti.Quiver.IsSource q ∧ ¬TauCeti.Quiver.IsSink q := by rfl

/-- The source of any arrow `u ⟶ v` is either a source vertex or a hidden vertex. -/
theorem isSource_or_isHidden_of_hom {u v : Q} (α : u ⟶ v) :
    TauCeti.Quiver.IsSource u ∨ IsHidden u := by
  by_cases hs : TauCeti.Quiver.IsSource u
  · exact Or.inl hs
  · exact Or.inr ⟨hs, fun hsink ↦ (hsink.isEmpty_hom v).false α⟩

end QuiverVertices

/-! ### Finite acyclic network quivers -/

/-- A finite acyclic neural network quiver with `d` labelled source (input) vertices, `k`
labelled sink (output) vertices, and no isolated vertices. -/
structure NetworkQuiver (Q : Type*) [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
    (d k : ℕ) where
  /-- The underlying directed graph is acyclic. -/
  isAcyclic : TauCeti.Quiver.IsAcyclic Q
  /-- Bijective labelling of the `d` input (source) neurons. -/
  inEquiv : Fin d ≃ {q : Q // TauCeti.Quiver.IsSource q}
  /-- Bijective labelling of the `k` output (sink) neurons. -/
  outEquiv : Fin k ≃ {q : Q // TauCeti.Quiver.IsSink q}
  /-- No vertex is both a source and a sink (no isolated vertices). -/
  not_source_and_sink : ∀ q : Q, ¬(TauCeti.Quiver.IsSource q ∧ TauCeti.Quiver.IsSink q)

section NetworkQuiverAPI

private lemma transGen_hom_imp_pos_path {Q : Type*} [Quiver Q] {u v : Q}
    (h : Relation.TransGen (fun a b : Q ↦ Nonempty (a ⟶ b)) u v) :
    ∃ p : Quiver.Path u v, 0 < p.length := by
  induction h using Relation.TransGen.head_induction_on with
  | single ha =>
    rcases ha with ⟨α⟩
    exact ⟨α.toPath, by simp⟩
  | head ha _ ihp =>
    rcases ha with ⟨α⟩
    rcases ihp with ⟨p, _⟩
    exact ⟨α.toPath.comp p, by simp⟩

variable {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)] {d k : ℕ}

/-- The `i`-th input (source) vertex of `arch`. -/
def NetworkQuiver.inVertex (arch : NetworkQuiver Q d k) (i : Fin d) : Q :=
  (arch.inEquiv i).1

/-- Unfolded definition of `NetworkQuiver.inVertex`. -/
theorem NetworkQuiver.inVertex_def (arch : NetworkQuiver Q d k) (i : Fin d) :
    arch.inVertex i = (arch.inEquiv i).1 := by rfl

/-- The `j`-th output (sink) vertex of `arch`. -/
def NetworkQuiver.outVertex (arch : NetworkQuiver Q d k) (j : Fin k) : Q :=
  (arch.outEquiv j).1

/-- Unfolded definition of `NetworkQuiver.outVertex`. -/
theorem NetworkQuiver.outVertex_def (arch : NetworkQuiver Q d k) (j : Fin k) :
    arch.outVertex j = (arch.outEquiv j).1 := by rfl

/-- Every `inVertex i` is a source vertex. -/
@[simp]
theorem NetworkQuiver.isSource_inVertex (arch : NetworkQuiver Q d k) (i : Fin d) :
    TauCeti.Quiver.IsSource (arch.inVertex i) :=
  (arch.inEquiv i).2

/-- Every `outVertex j` is a sink vertex. -/
@[simp]
theorem NetworkQuiver.isSink_outVertex (arch : NetworkQuiver Q d k) (j : Fin k) :
    TauCeti.Quiver.IsSink (arch.outVertex j) :=
  (arch.outEquiv j).2

/-- No `outVertex j` is a source vertex. -/
@[simp]
theorem NetworkQuiver.not_isSource_outVertex (arch : NetworkQuiver Q d k) (j : Fin k) :
    ¬TauCeti.Quiver.IsSource (arch.outVertex j) :=
  fun hs ↦ arch.not_source_and_sink (arch.outVertex j) ⟨hs, arch.isSink_outVertex j⟩

/-- No `inVertex i` is a sink vertex. -/
@[simp]
theorem NetworkQuiver.not_isSink_inVertex (arch : NetworkQuiver Q d k) (i : Fin d) :
    ¬TauCeti.Quiver.IsSink (arch.inVertex i) :=
  fun hs ↦ arch.not_source_and_sink (arch.inVertex i) ⟨arch.isSource_inVertex i, hs⟩

/-- No `inVertex i` is a hidden vertex. -/
theorem NetworkQuiver.not_isHidden_inVertex (arch : NetworkQuiver Q d k) (i : Fin d) :
    ¬IsHidden (arch.inVertex i) := by
  simp [arch.isSource_inVertex i]

/-- No `outVertex j` is a hidden vertex. -/
theorem NetworkQuiver.not_isHidden_outVertex (arch : NetworkQuiver Q d k) (j : Fin k) :
    ¬IsHidden (arch.outVertex j) := by
  simp [arch.isSink_outVertex j]

/-- Input vertex indexing is injective. -/
theorem NetworkQuiver.inVertex_injective (arch : NetworkQuiver Q d k) :
    Function.Injective arch.inVertex :=
  fun _ _ h ↦ arch.inEquiv.injective (Subtype.ext h)

/-- Output vertex indexing is injective. -/
theorem NetworkQuiver.outVertex_injective (arch : NetworkQuiver Q d k) :
    Function.Injective arch.outVertex :=
  fun _ _ h ↦ arch.outEquiv.injective (Subtype.ext h)

/-- Inverse of `inEquiv` on `inVertex i` recovers `i`. -/
@[simp]
theorem NetworkQuiver.inEquiv_symm_inVertex (arch : NetworkQuiver Q d k) (i : Fin d) :
    arch.inEquiv.symm ⟨arch.inVertex i, arch.isSource_inVertex i⟩ = i :=
  arch.inEquiv.symm_apply_apply i

/-- Applying `inVertex` to `inEquiv.symm ⟨q, hq⟩` recovers `q`. -/
@[simp]
theorem NetworkQuiver.inVertex_inEquiv_symm (arch : NetworkQuiver Q d k) {q : Q}
    (hq : TauCeti.Quiver.IsSource q) :
    arch.inVertex (arch.inEquiv.symm ⟨q, hq⟩) = q :=
  congrArg Subtype.val (arch.inEquiv.apply_symm_apply ⟨q, hq⟩)

/-- Applying `outVertex` to `outEquiv.symm ⟨q, hq⟩` recovers `q`. -/
@[simp]
theorem NetworkQuiver.outVertex_outEquiv_symm (arch : NetworkQuiver Q d k) {q : Q}
    (hq : TauCeti.Quiver.IsSink q) :
    arch.outVertex (arch.outEquiv.symm ⟨q, hq⟩) = q :=
  congrArg Subtype.val (arch.outEquiv.apply_symm_apply ⟨q, hq⟩)

/-- Input and output vertices are always distinct. -/
theorem NetworkQuiver.inVertex_ne_outVertex (arch : NetworkQuiver Q d k) (i : Fin d)
    (j : Fin k) : arch.inVertex i ≠ arch.outVertex j :=
  fun h ↦ arch.not_isSource_outVertex j (h ▸ arch.isSource_inVertex i)

/-- The direct-predecessor relation `u ≺ v ↔ Nonempty (u ⟶ v)` on a finite acyclic network quiver
is well-founded. -/
theorem NetworkQuiver.wellFounded_arrow (arch : NetworkQuiver Q d k) :
    WellFounded (fun u v : Q ↦ Nonempty (u ⟶ v)) := by
  have hwf : WellFounded (Relation.TransGen (fun u v : Q ↦ Nonempty (u ⟶ v))) :=
    @Finite.wellFounded_of_trans_of_irrefl Q _ _
      ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
      ⟨fun u hu ↦ by
        rcases transGen_hom_imp_pos_path hu with ⟨p, hp⟩
        exact TauCeti.Quiver.IsAcyclic.not_length_pos arch.isAcyclic p hp⟩
  exact Subrelation.wf (fun {_ _} h ↦ Relation.TransGen.single h) hwf

/-- Topological induction along incoming arrows in `arch`. -/
theorem NetworkQuiver.induction (arch : NetworkQuiver Q d k) {P : Q → Prop}
    (hStep : ∀ q : Q, (∀ u : Q, (u ⟶ q) → P u) → P q) (q : Q) : P q :=
  (NetworkQuiver.wellFounded_arrow arch).induction q fun v ih ↦ hStep v fun u α ↦ ih u ⟨α⟩

/-- Any network quiver containing at least one vertex has at least one input vertex (`0 < d`). -/
theorem NetworkQuiver.pos_in_of_vertex (arch : NetworkQuiver Q d k) (q : Q) : 0 < d := by
  refine arch.induction (P := fun _ ↦ 0 < d) (fun v ih ↦ ?_) q
  by_cases hs : TauCeti.Quiver.IsSource v
  · exact Fin.pos (arch.inEquiv.symm ⟨v, hs⟩)
  · simp only [TauCeti.Quiver.isSource_iff, not_forall, not_isEmpty_iff] at hs
    rcases hs with ⟨u, ⟨α⟩⟩
    exact ih u α

/-- Any network quiver with `0 < k` output neurons has `0 < d` input neurons. -/
theorem NetworkQuiver.pos_in_of_pos_out (arch : NetworkQuiver Q d k) (hk : 0 < k) : 0 < d :=
  arch.pos_in_of_vertex (arch.outVertex ⟨0, hk⟩)

/-- Between any two vertices of `arch`, there are only finitely many directed paths. -/
theorem NetworkQuiver.finite_path (arch : NetworkQuiver Q d k) (u v : Q) :
    Finite (Quiver.Path u v) := by
  have hAll : Finite (Σ a b : Q, Quiver.Path a b) :=
    TauCeti.finite_paths_of_isAcyclic arch.isAcyclic
  refine Finite.of_injective (fun p : Quiver.Path u v ↦ (⟨u, v, p⟩ : Σ a b : Q, Quiver.Path a b))
    fun p₁ p₂ h ↦ ?_
  simpa using h

end NetworkQuiverAPI

/-! ### Thin quiver representations and neural networks -/

/-- The representation space $\mathrm{Rep}(Q)$ of thin real quiver representations assigning the
1-dimensional vector space $\mathbb{R}$ to every vertex of `Q`. -/
abbrev ThinQuiverRep (Q : Type*) [Quiver Q] := TauCeti.RepSpace ℝ Q (fun _ ↦ ℝ)

/-- A feed-forward neural network `(W, f)` over `arch : NetworkQuiver Q d k`, consisting of a thin
real quiver representation `weights` and neuron-wise activation functions `act` equal to `id` on
all source and sink vertices. -/
@[ext]
structure NeuralNetwork {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
    {d k : ℕ} (arch : NetworkQuiver Q d k) where
  /-- Thin quiver representation $W \in \mathrm{Rep}(Q)$ encoding the scalar arrow weights. -/
  weights : ThinQuiverRep Q
  /-- Neuron-wise activation functions $f = (f_q)_{q \in Q_0}$. -/
  act : Q → ℝ → ℝ
  /-- Source (input) neurons have identity activation function. -/
  act_source : ∀ q : Q, TauCeti.Quiver.IsSource q → act q = id
  /-- Sink (output) neurons have identity activation function. -/
  act_sink : ∀ q : Q, TauCeti.Quiver.IsSink q → act q = id

section FeedForward

variable {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)] {d k : ℕ}
variable {arch : NetworkQuiver Q d k}

/-- Recursive neuron activation $a(W, f)_q(x)$ on input $x \in \mathbb{R}^d$, equal to $x_i$ on the
$i$-th input vertex and $f_q(\sum_{\alpha : u \to q} W_\alpha a(W, f)_u(x))$ otherwise. -/
noncomputable def NeuralNetwork.activation (N : NeuralNetwork arch) (q : Q)
    (x : Fin d → ℝ) : ℝ :=
  arch.wellFounded_arrow.fix
    (fun v rec ↦ by
      classical
      let _ : Fintype Q := Fintype.ofFinite Q
      let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
      exact if hv : TauCeti.Quiver.IsSource v then x (arch.inEquiv.symm ⟨v, hv⟩)
        else N.act v (∑ u : Q, ∑ α : (u ⟶ v), N.weights u v α (rec u ⟨α⟩))) q

/-- Pre-activation $p(W, f)_q(x)$ of neuron `q` on input $x \in \mathbb{R}^d$, set to `1` on input
(source) neurons and equal to $\sum_{\alpha : u \to q} W_\alpha a(W, f)_u(x)$ otherwise. -/
noncomputable def NeuralNetwork.preActivation (N : NeuralNetwork arch) (q : Q)
    (x : Fin d → ℝ) : ℝ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
  exact if TauCeti.Quiver.IsSource q then 1
    else ∑ u : Q, ∑ α : (u ⟶ q), N.weights u q α (N.activation u x)

/-- Pre-activation at any source vertex equals `1`. -/
theorem NeuralNetwork.preActivation_of_isSource (N : NeuralNetwork arch) {q : Q}
    (hq : TauCeti.Quiver.IsSource q) (x : Fin d → ℝ) : N.preActivation q x = 1 := by
  classical
  simp [NeuralNetwork.preActivation, hq]

/-- Pre-activation at the `i`-th input vertex equals `1`. -/
@[simp]
theorem NeuralNetwork.preActivation_inVertex (N : NeuralNetwork arch) (i : Fin d)
    (x : Fin d → ℝ) : N.preActivation (arch.inVertex i) x = 1 :=
  N.preActivation_of_isSource (arch.isSource_inVertex i) x

end FeedForward

section FeedForwardFintype

variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ u v : Q, Fintype (u ⟶ v)] {d k : ℕ}
variable {arch : NetworkQuiver Q d k}

/-- Pre-activation at any non-source vertex sums incoming weighted activations. -/
theorem NeuralNetwork.preActivation_of_not_isSource (N : NeuralNetwork arch) {q : Q}
    (hq : ¬TauCeti.Quiver.IsSource q) (x : Fin d → ℝ) :
    N.preActivation q x = ∑ u : Q, ∑ α : (u ⟶ q), N.weights u q α (N.activation u x) := by
  classical
  simp only [NeuralNetwork.preActivation, hq, ↓reduceIte]
  congr!

end FeedForwardFintype

section FeedForwardRest

variable {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)] {d k : ℕ}
variable {arch : NetworkQuiver Q d k}

/-- Activation at any source vertex reads the corresponding input feature. -/
theorem NeuralNetwork.activation_of_isSource (N : NeuralNetwork arch) {q : Q}
    (hq : TauCeti.Quiver.IsSource q) (x : Fin d → ℝ) :
    N.activation q x = x (arch.inEquiv.symm ⟨q, hq⟩) := by
  unfold NeuralNetwork.activation
  rw [WellFounded.fix_eq]
  simp [hq]

/-- Activation at the `i`-th input vertex equals `x i`. -/
@[simp]
theorem NeuralNetwork.activation_inVertex (N : NeuralNetwork arch) (i : Fin d)
    (x : Fin d → ℝ) : N.activation (arch.inVertex i) x = x i := by
  rw [N.activation_of_isSource (arch.isSource_inVertex i) x, arch.inEquiv_symm_inVertex]

/-- Activation at any non-source vertex applies `N.act q` to `N.preActivation q x`. -/
theorem NeuralNetwork.activation_of_not_isSource (N : NeuralNetwork arch) {q : Q}
    (hq : ¬TauCeti.Quiver.IsSource q) (x : Fin d → ℝ) :
    N.activation q x = N.act q (N.preActivation q x) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
  rw [N.preActivation_of_not_isSource hq x]
  unfold NeuralNetwork.activation
  rw [WellFounded.fix_eq]
  simp only [hq, ↓reduceDIte]

/-- Activation at any sink (output) vertex equals its pre-activation. -/
theorem NeuralNetwork.activation_of_isSink (N : NeuralNetwork arch) {q : Q}
    (hq : TauCeti.Quiver.IsSink q) (x : Fin d → ℝ) :
    N.activation q x = N.preActivation q x := by
  have hns : ¬TauCeti.Quiver.IsSource q := fun hs ↦ arch.not_source_and_sink q ⟨hs, hq⟩
  rw [N.activation_of_not_isSource hns x, N.act_sink q hq, id_eq]

/-- Activation at the `j`-th output vertex equals its pre-activation. -/
@[simp]
theorem NeuralNetwork.activation_outVertex (N : NeuralNetwork arch) (j : Fin k)
    (x : Fin d → ℝ) :
    N.activation (arch.outVertex j) x = N.preActivation (arch.outVertex j) x :=
  N.activation_of_isSink (arch.isSink_outVertex j) x

/-- The feed-forward logit network function $\Psi(W, f) : \mathbb{R}^d \to \mathbb{R}^k$. -/
noncomputable def NeuralNetwork.networkFunction (N : NeuralNetwork arch)
    (x : Fin d → ℝ) : Fin k → ℝ :=
  fun j ↦ N.activation (arch.outVertex j) x

/-- Unfolded definition of `NeuralNetwork.networkFunction`. -/
theorem NeuralNetwork.networkFunction_def (N : NeuralNetwork arch) (x : Fin d → ℝ) :
    N.networkFunction x = fun j ↦ N.activation (arch.outVertex j) x := by rfl

/-- Coordinate evaluation of `NeuralNetwork.networkFunction`. -/
@[simp]
theorem NeuralNetwork.networkFunction_apply (N : NeuralNetwork arch) (x : Fin d → ℝ)
    (j : Fin k) :
    N.networkFunction x j = N.activation (arch.outVertex j) x := by rfl

/-- The linear neural network $(V, 1)$ with fixed thin quiver representation `V` and identity
activation function at every neuron. -/
def linearNetwork (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) : NeuralNetwork arch where
  weights := V
  act := fun _ ↦ id
  act_source := fun _ _ ↦ rfl
  act_sink := fun _ _ ↦ rfl

/-- Weights of `linearNetwork arch V` equal `V`. -/
@[simp]
theorem linearNetwork_weights (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) :
    (linearNetwork arch V).weights = V := by rfl

/-- Every neuron of `linearNetwork arch V` has identity activation function. -/
@[simp]
theorem linearNetwork_act (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) (q : Q) :
    (linearNetwork arch V).act q = id := by rfl

/-- At any non-source vertex, activation and pre-activation of `linearNetwork arch V` coincide. -/
theorem linearNetwork_activation_of_not_isSource (arch : NetworkQuiver Q d k)
    (V : ThinQuiverRep Q) {q : Q} (hq : ¬TauCeti.Quiver.IsSource q) (x : Fin d → ℝ) :
    (linearNetwork arch V).activation q x = (linearNetwork arch V).preActivation q x := by
  rw [(linearNetwork arch V).activation_of_not_isSource hq x, linearNetwork_act, id_eq]

/-! ### Knowledge map, representation evaluation, path contraction, and induced matrices -/

/-- Domain condition for the knowledge map $\varphi(W, f)(x)$: every hidden neuron has nonzero
pre-activation on `x`. -/
def NeuralNetwork.ValidInput (N : NeuralNetwork arch) (x : Fin d → ℝ) : Prop :=
  ∀ q : Q, IsHidden q → N.preActivation q x ≠ 0

/-- Unfolded definition of `NeuralNetwork.ValidInput`. -/
@[simp]
theorem NeuralNetwork.validInput_iff (N : NeuralNetwork arch) (x : Fin d → ℝ) :
    N.ValidInput x ↔ ∀ q : Q, IsHidden q → N.preActivation q x ≠ 0 := by rfl

/-- Under `N.ValidInput x`, the pre-activation at the source of every arrow `α : u ⟶ v` is
nonzero. -/
theorem NeuralNetwork.ValidInput.preActivation_ne_zero_of_hom {N : NeuralNetwork arch}
    {x : Fin d → ℝ} (hx : N.ValidInput x) {u v : Q} (α : u ⟶ v) :
    N.preActivation u x ≠ 0 := by
  rcases isSource_or_isHidden_of_hom α with hs | hh
  · rw [N.preActivation_of_isSource hs x]
    exact one_ne_zero
  · exact hx u hh

/-- The knowledge map $\varphi(W, f) : \mathbb{R}^d \to \mathrm{Rep}(Q)$ sending an input sample
`x` to the thin quiver representation with arrow map
$W_\alpha \cdot \frac{a(W, f)_{s(\alpha)}(x)}{p(W, f)_{s(\alpha)}(x)}$. -/
noncomputable def NeuralNetwork.knowledgeMap (N : NeuralNetwork arch) (x : Fin d → ℝ) :
    ThinQuiverRep Q :=
  fun u v α ↦ (N.activation u x / N.preActivation u x) • N.weights u v α

/-- Unfolded definition of `NeuralNetwork.knowledgeMap`. -/
theorem NeuralNetwork.knowledgeMap_def (N : NeuralNetwork arch) (x : Fin d → ℝ) :
    N.knowledgeMap x =
      fun u v α ↦ (N.activation u x / N.preActivation u x) • N.weights u v α := by rfl

/-- Evaluation of `NeuralNetwork.knowledgeMap` on an arrow `α : u ⟶ v`. -/
@[simp]
theorem NeuralNetwork.knowledgeMap_apply (N : NeuralNetwork arch) (x : Fin d → ℝ)
    {u v : Q} (α : u ⟶ v) :
    N.knowledgeMap x u v α = (N.activation u x / N.preActivation u x) • N.weights u v α := by rfl

/-- On an arrow out of the `i`-th input vertex, `knowledgeMap` scales the weight by `x i` (and
leaves the weight unchanged on bias inputs where `x i = 1`). -/
theorem NeuralNetwork.knowledgeMap_inVertex (N : NeuralNetwork arch) (x : Fin d → ℝ)
    (i : Fin d) {v : Q} (α : arch.inVertex i ⟶ v) :
    N.knowledgeMap x (arch.inVertex i) v α = x i • N.weights (arch.inVertex i) v α := by
  simp

/-- Representation evaluation map $\mathrm{ev}_{1_d} : \mathrm{Rep}(Q) \to \mathbb{R}^k$ defined
by $\mathrm{ev}_{1_d}(V) = \Psi(V, 1)(1_d)$. -/
noncomputable def evalRepOnes (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) : Fin k → ℝ :=
  (linearNetwork arch V).networkFunction 1

/-- Unfolded definition of `evalRepOnes`. -/
theorem evalRepOnes_def (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) :
    evalRepOnes arch V = (linearNetwork arch V).networkFunction 1 := by rfl

/-- Coordinate evaluation of `evalRepOnes`. -/
@[simp]
theorem evalRepOnes_apply (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) (j : Fin k) :
    evalRepOnes arch V j = (linearNetwork arch V).activation (arch.outVertex j) 1 := by rfl

/-- Sum of path weights $\sum_{\gamma : u \leadsto v} V(\gamma)(1)$ between two vertices `u` and
`v` in a finite acyclic network quiver. -/
noncomputable def pathSum (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) (u v : Q) : ℝ := by
  have : Finite (Quiver.Path u v) := arch.finite_path u v
  let _ : Fintype (Quiver.Path u v) := Fintype.ofFinite (Quiver.Path u v)
  exact ∑ γ : Quiver.Path u v, V.evalPath γ 1

/-- Explicit `Fintype` sum formula for `pathSum`. -/
theorem pathSum_eq_sum (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) (u v : Q)
    [Fintype (Quiver.Path u v)] :
    pathSum arch V u v = ∑ γ : Quiver.Path u v, V.evalPath γ 1 := by
  unfold pathSum
  congr!

/-- Tensor network / path contraction map
$\pi : \mathrm{Rep}(Q) \to \mathrm{Mat}_{\mathbb{R}}(k, d)$ sending a thin representation `V` to
its input-to-output path-sum matrix. -/
noncomputable def contractMatrix (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) :
    Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun j i ↦ pathSum arch V (arch.inVertex i) (arch.outVertex j)

/-- Unfolded definition of `contractMatrix`. -/
theorem contractMatrix_def (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) :
    contractMatrix arch V =
      Matrix.of fun j i ↦ pathSum arch V (arch.inVertex i) (arch.outVertex j) := by rfl

/-- Entry `(j, i)` of `contractMatrix arch V`. -/
@[simp]
theorem contractMatrix_apply (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q)
    (j : Fin k) (i : Fin d) :
    contractMatrix arch V j i = pathSum arch V (arch.inVertex i) (arch.outVertex j) := by rfl

/-- The matrix $\mathrm{M}(W, f)(x) = \pi(\varphi(W, f)(x)) \in \mathrm{Mat}_{\mathbb{R}}(k, d)$
induced by a neural network `N` on an input sample `x`. -/
noncomputable def NeuralNetwork.inducedMatrix (N : NeuralNetwork arch) (x : Fin d → ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  contractMatrix arch (N.knowledgeMap x)

/-- Unfolded definition of `NeuralNetwork.inducedMatrix`. -/
theorem NeuralNetwork.inducedMatrix_def (N : NeuralNetwork arch) (x : Fin d → ℝ) :
    N.inducedMatrix x = contractMatrix arch (N.knowledgeMap x) := by rfl

/-- Entry `(j, i)` of `N.inducedMatrix x`. -/
@[simp]
theorem NeuralNetwork.inducedMatrix_apply (N : NeuralNetwork arch) (x : Fin d → ℝ)
    (j : Fin k) (i : Fin d) :
    N.inducedMatrix x j i = pathSum arch (N.knowledgeMap x) (arch.inVertex i) (arch.outVertex j) :=
  by rfl

/-- Matrix evaluation map $\mathrm{ev}_1 : \mathrm{Mat}_{\mathbb{R}}(k, d) \to \mathbb{R}^k$
sending `M` to $M 1_d$. -/
def evalMatOnes {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) : Fin k → ℝ :=
  M *ᵥ 1

/-- Unfolded definition of `evalMatOnes`. -/
theorem evalMatOnes_def {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) :
    evalMatOnes M = M *ᵥ 1 := by rfl

/-- Coordinate formula for `evalMatOnes`: row sum of the `j`-th row of `M`. -/
@[simp]
theorem evalMatOnes_apply {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) (j : Fin k) :
    evalMatOnes M j = ∑ i : Fin d, M j i := by
  simp [evalMatOnes, Matrix.mulVec, dotProduct]

/-! ### Morphisms and isomorphisms of neural networks -/

/-- A morphism of neural networks $\tau : (W, f) \to (V, g)$: a morphism of quiver representations
$\tau : W \to V$ in `TauCeti.QuiverRep ℝ Q` that acts as the identity on all source and sink
vertices and intertwines the activation functions $\tau_q \circ f_q = g_q \circ \tau_q$. -/
@[ext]
structure NeuralNetworkHom (N₁ N₂ : NeuralNetwork arch) where
  /-- Underlying morphism of quiver representations in `TauCeti.QuiverRep ℝ Q`. -/
  hom : N₁.weights.toQuiverRep ⟶ N₂.weights.toQuiverRep
  /-- Vertex map is the identity at every source (input) vertex. -/
  hom_source : ∀ q : Q, TauCeti.Quiver.IsSource q →
    (hom.app ((Paths.of Q).obj q)).hom = LinearMap.id
  /-- Vertex map is the identity at every sink (output) vertex. -/
  hom_sink : ∀ q : Q, TauCeti.Quiver.IsSink q →
    (hom.app ((Paths.of Q).obj q)).hom = LinearMap.id
  /-- Vertex maps intertwine neuron-wise activation functions. -/
  comm_act : ∀ (q : Q) (z : ℝ),
    (hom.app ((Paths.of Q).obj q)).hom (N₁.act q z) =
      N₂.act q ((hom.app ((Paths.of Q).obj q)).hom z)

/-- The `ℝ`-linear map $\tau_q : \mathbb{R} \to_{\mathbb{R}} \mathbb{R}$ of `τ` at vertex `q`. -/
def NeuralNetworkHom.vertexMap {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) (q : Q) : ℝ →ₗ[ℝ] ℝ :=
  (τ.hom.app ((Paths.of Q).obj q)).hom

/-- Vertex map of a neural network morphism at a source vertex is `LinearMap.id`. -/
@[simp]
theorem NeuralNetworkHom.vertexMap_of_isSource {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) {q : Q} (hq : TauCeti.Quiver.IsSource q) :
    τ.vertexMap q = LinearMap.id :=
  τ.hom_source q hq

/-- Vertex map of a neural network morphism at a sink vertex is `LinearMap.id`. -/
@[simp]
theorem NeuralNetworkHom.vertexMap_of_isSink {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) {q : Q} (hq : TauCeti.Quiver.IsSink q) :
    τ.vertexMap q = LinearMap.id :=
  τ.hom_sink q hq

/-- Vertex map of a neural network morphism at `arch.inVertex i` is `LinearMap.id`. -/
theorem NeuralNetworkHom.vertexMap_inVertex {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) (i : Fin d) :
    τ.vertexMap (arch.inVertex i) = LinearMap.id :=
  τ.hom_source _ (arch.isSource_inVertex i)

/-- Vertex map of a neural network morphism at `arch.outVertex j` is `LinearMap.id`. -/
theorem NeuralNetworkHom.vertexMap_outVertex {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) (j : Fin k) :
    τ.vertexMap (arch.outVertex j) = LinearMap.id :=
  τ.hom_sink _ (arch.isSink_outVertex j)

/-- Quiver-representation naturality $\tau_v \circ W_\alpha = V_\alpha \circ \tau_u$ on each arrow
`α : u ⟶ v`. -/
theorem NeuralNetworkHom.comp_weights {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) {u v : Q} (α : u ⟶ v) :
    (τ.vertexMap v).comp (N₁.weights u v α) = (N₂.weights u v α).comp (τ.vertexMap u) := by
  have hnat := congrArg ModuleCat.Hom.hom (τ.hom.naturality ((Paths.of Q).map α))
  have hx : (N₁.weights.toQuiverRep.map ((Paths.of Q).map α)).hom = N₁.weights u v α :=
    congrArg ModuleCat.Hom.hom (N₁.weights.toQuiverRep_map_toPath α)
  have hy : (N₂.weights.toQuiverRep.map ((Paths.of Q).map α)).hom = N₂.weights u v α :=
    congrArg ModuleCat.Hom.hom (N₂.weights.toQuiverRep_map_toPath α)
  refine LinearMap.ext fun z ↦ ?_
  have hz := LinearMap.congr_fun hnat z
  change τ.vertexMap v ((N₁.weights.toQuiverRep.map ((Paths.of Q).map α)).hom z) =
    (N₂.weights.toQuiverRep.map ((Paths.of Q).map α)).hom (τ.vertexMap u z) at hz
  rw [hx, hy] at hz
  exact hz

/-- Element-level arrow naturality $\tau_v (W_\alpha z) = V_\alpha (\tau_u z)$. -/
theorem NeuralNetworkHom.vertexMap_weights_apply {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) {u v : Q} (α : u ⟶ v) (z : ℝ) :
    τ.vertexMap v (N₁.weights u v α z) = N₂.weights u v α (τ.vertexMap u z) :=
  LinearMap.congr_fun (τ.comp_weights α) z

/-- Vertex maps of `τ` intertwine neuron-wise activation functions. -/
theorem NeuralNetworkHom.vertexMap_act {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) (q : Q) (z : ℝ) :
    τ.vertexMap q (N₁.act q z) = N₂.act q (τ.vertexMap q z) :=
  τ.comm_act q z

/-- An isomorphism of neural networks $\tau : (W, f) \xrightarrow{\sim} (V, g)$: an isomorphism of
quiver representations whose forward morphism is a morphism of neural networks. -/
@[ext]
structure NeuralNetworkIso (N₁ N₂ : NeuralNetwork arch) where
  /-- Underlying isomorphism of quiver representations in `TauCeti.QuiverRep ℝ Q`. -/
  iso : N₁.weights.toQuiverRep ≅ N₂.weights.toQuiverRep
  /-- Vertex map is the identity at every source (input) vertex. -/
  hom_source : ∀ q : Q, TauCeti.Quiver.IsSource q →
    (iso.hom.app ((Paths.of Q).obj q)).hom = LinearMap.id
  /-- Vertex map is the identity at every sink (output) vertex. -/
  hom_sink : ∀ q : Q, TauCeti.Quiver.IsSink q →
    (iso.hom.app ((Paths.of Q).obj q)).hom = LinearMap.id
  /-- Vertex maps intertwine neuron-wise activation functions. -/
  comm_act : ∀ (q : Q) (z : ℝ),
    (iso.hom.app ((Paths.of Q).obj q)).hom (N₁.act q z) =
      N₂.act q ((iso.hom.app ((Paths.of Q).obj q)).hom z)

/-- Underlying morphism of neural networks of `τ : NeuralNetworkIso N₁ N₂`. -/
def NeuralNetworkIso.toHom {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) : NeuralNetworkHom N₁ N₂ where
  hom := τ.iso.hom
  hom_source := τ.hom_source
  hom_sink := τ.hom_sink
  comm_act := τ.comm_act

/-- Associated element of `TauCeti.GaugeGroup ℝ (fun _ ↦ ℝ)` induced by `τ.iso`. -/
def NeuralNetworkIso.gauge {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) : TauCeti.GaugeGroup ℝ (fun _ : Q ↦ ℝ) :=
  TauCeti.RepSpace.gaugeOfIso τ.iso

/-- Evaluation of `τ.gauge` at `q` equals `(τ.iso.app ((Paths.of Q).obj q)).toLinearEquiv`. -/
theorem NeuralNetworkIso.gauge_apply {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (q : Q) :
    τ.gauge q = (τ.iso.app ((Paths.of Q).obj q)).toLinearEquiv := by rfl

/-- The `ℝ`-linear equivalence $\tau_q : \mathbb{R} \simeq_{\mathbb{R}} \mathbb{R}$ at `q`. -/
def NeuralNetworkIso.vertexEquiv {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (q : Q) : ℝ ≃ₗ[ℝ] ℝ :=
  τ.gauge q

/-- Underlying linear map of `τ.vertexEquiv q` agrees with `τ.toHom.vertexMap q`. -/
@[simp]
theorem NeuralNetworkIso.vertexEquiv_toLinearMap {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (q : Q) :
    (τ.vertexEquiv q).toLinearMap = τ.toHom.vertexMap q := by rfl

/-- Application of `τ.vertexEquiv q` agrees with `τ.toHom.vertexMap q`. -/
@[simp]
theorem NeuralNetworkIso.vertexEquiv_apply {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (q : Q) (z : ℝ) :
    τ.vertexEquiv q z = τ.toHom.vertexMap q z := by rfl

/-- At a source vertex `q`, `τ.gauge q` is `LinearEquiv.refl ℝ ℝ`. -/
@[simp]
theorem NeuralNetworkIso.gauge_of_isSource {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) {q : Q} (hq : TauCeti.Quiver.IsSource q) :
    τ.gauge q = LinearEquiv.refl ℝ ℝ := by
  ext z
  change τ.toHom.vertexMap q z = z
  simp [hq]

/-- At a sink vertex `q`, `τ.gauge q` is `LinearEquiv.refl ℝ ℝ`. -/
@[simp]
theorem NeuralNetworkIso.gauge_of_isSink {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) {q : Q} (hq : TauCeti.Quiver.IsSink q) :
    τ.gauge q = LinearEquiv.refl ℝ ℝ := by
  ext z
  change τ.toHom.vertexMap q z = z
  simp [hq]

/-- The scalar $\tau_q(1) \in \mathbb{R}^\times$ is nonzero at every vertex `q`. -/
theorem NeuralNetworkIso.vertexMap_one_ne_zero {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (q : Q) :
    τ.toHom.vertexMap q 1 ≠ 0 := by
  rw [← τ.vertexEquiv_apply]
  exact (map_ne_zero_iff (τ.vertexEquiv q) (τ.vertexEquiv q).injective).mpr one_ne_zero

/-- Identity isomorphism of a neural network. -/
def NeuralNetworkIso.refl (N : NeuralNetwork arch) : NeuralNetworkIso N N where
  iso := Iso.refl _
  hom_source := fun _ _ ↦ rfl
  hom_sink := fun _ _ ↦ rfl
  comm_act := fun _ _ ↦ rfl

/-- Inverse of an isomorphism of neural networks. -/
def NeuralNetworkIso.symm {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) : NeuralNetworkIso N₂ N₁ where
  iso := τ.iso.symm
  hom_source q hq := LinearMap.ext fun z ↦ by
    change (τ.gauge q).symm z = z
    rw [τ.gauge_of_isSource hq]
    rfl
  hom_sink q hq := LinearMap.ext fun z ↦ by
    change (τ.gauge q).symm z = z
    rw [τ.gauge_of_isSink hq]
    rfl
  comm_act q z := by
    apply (τ.vertexEquiv q).injective
    have hz : τ.vertexEquiv q ((τ.iso.inv.app ((Paths.of Q).obj q)).hom z) = z :=
      (τ.vertexEquiv q).apply_symm_apply z
    calc
      τ.vertexEquiv q ((τ.iso.inv.app ((Paths.of Q).obj q)).hom (N₂.act q z))
          = N₂.act q z := (τ.vertexEquiv q).apply_symm_apply (N₂.act q z)
      _ = N₂.act q (τ.vertexEquiv q ((τ.iso.inv.app ((Paths.of Q).obj q)).hom z)) := by rw [hz]
      _ = τ.vertexEquiv q (N₁.act q ((τ.iso.inv.app ((Paths.of Q).obj q)).hom z)) :=
        (τ.comm_act q _).symm

/-- Composition of two isomorphisms of neural networks. -/
def NeuralNetworkIso.trans {N₁ N₂ N₃ : NeuralNetwork arch}
    (τ₁ : NeuralNetworkIso N₁ N₂) (τ₂ : NeuralNetworkIso N₂ N₃) :
    NeuralNetworkIso N₁ N₃ where
  iso := τ₁.iso ≪≫ τ₂.iso
  hom_source q hq := LinearMap.ext fun z ↦ by
    change τ₂.toHom.vertexMap q (τ₁.toHom.vertexMap q z) = z
    rw [τ₁.toHom.vertexMap_of_isSource hq, τ₂.toHom.vertexMap_of_isSource hq]
    rfl
  hom_sink q hq := LinearMap.ext fun z ↦ by
    change τ₂.toHom.vertexMap q (τ₁.toHom.vertexMap q z) = z
    rw [τ₁.toHom.vertexMap_of_isSink hq, τ₂.toHom.vertexMap_of_isSink hq]
    rfl
  comm_act q z := by
    change τ₂.toHom.vertexMap q (τ₁.toHom.vertexMap q (N₁.act q z)) =
      N₃.act q (τ₂.toHom.vertexMap q (τ₁.toHom.vertexMap q z))
    rw [τ₁.toHom.vertexMap_act, τ₂.toHom.vertexMap_act]

/-- Two neural networks `(W, f)` and `(V, g)` on `arch` are isomorphic, denoted
$(W, f) \cong (V, g)$, if there exists an isomorphism `NeuralNetworkIso N₁ N₂`. -/
def IsIsomorphic (N₁ N₂ : NeuralNetwork arch) : Prop :=
  Nonempty (NeuralNetworkIso N₁ N₂)

/-- Unfolded characterization of `IsIsomorphic`. -/
@[simp]
theorem isIsomorphic_iff (N₁ N₂ : NeuralNetwork arch) :
    IsIsomorphic N₁ N₂ ↔ Nonempty (NeuralNetworkIso N₁ N₂) := by rfl

/-- Isomorphism of neural networks is an equivalence relation. -/
theorem equivalence_isIsomorphic : Equivalence (@IsIsomorphic Q _ _ _ d k arch) :=
  ⟨fun N ↦ ⟨.refl N⟩, fun ⟨τ⟩ ↦ ⟨τ.symm⟩, fun ⟨τ₁⟩ ⟨τ₂⟩ ↦ ⟨τ₁.trans τ₂⟩⟩

end FeedForwardRest

/-! ### Classification decision regions in matrix space -/

/-- The class-`j` decision region $\mathcal{M}_j \subseteq \mathrm{Mat}_{\mathbb{R}}(k, d)$
consisting of matrices whose `j`-th row sum strictly exceeds every other row sum. -/
def decisionRegion (k d : ℕ) (j : Fin k) : Set (Matrix (Fin k) (Fin d) ℝ) :=
  {M | ∀ i : Fin k, j ≠ i → evalMatOnes M i < evalMatOnes M j}

/-- Membership characterization for `decisionRegion`. -/
@[simp]
theorem mem_decisionRegion_iff {k d : ℕ} {j : Fin k} {M : Matrix (Fin k) (Fin d) ℝ} :
    M ∈ decisionRegion k d j ↔ ∀ i : Fin k, j ≠ i → evalMatOnes M i < evalMatOnes M j := by
  rfl

/-- The undecided / tie set $\mathcal{M}_0 = \mathrm{Mat}_{\mathbb{R}}(k, d) \setminus
\bigcup_{j=1}^k \mathcal{M}_j$. -/
def undecidedRegion (k d : ℕ) : Set (Matrix (Fin k) (Fin d) ℝ) :=
  Set.univ \ ⋃ j : Fin k, decisionRegion k d j

/-- Membership characterization for `undecidedRegion`. -/
@[simp]
theorem mem_undecidedRegion_iff {k d : ℕ} {M : Matrix (Fin k) (Fin d) ℝ} :
    M ∈ undecidedRegion k d ↔ ∀ j : Fin k, M ∉ decisionRegion k d j := by
  simp [undecidedRegion]

end Papers.arxiv_2409_13163
