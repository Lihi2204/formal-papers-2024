module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Positivity

/-!
# Turán-Suitable Partitions, Abstract Chromatic Number, and General ESS Transfer

Formalization of Section 1 of Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya,
*On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 89–159), plus the edge-count
Erdős–Stone–Simonovits benchmark from Section 3 (line 232).

## Main declarations

- **Complete multipartite predicates (`Papers.«arxiv-2410.09617»`)**:
  `IsCompleteMultipartiteWithParts`, `isCompleteMultipartiteWithParts_def`,
  `isCompleteMultipartiteWithParts_iff`, `isCompleteMultipartiteWithParts_congr`,
  `IsCompleteMultipartiteWithParts.isIndContained_completeEquipartiteGraph`,
  `isCompleteMultipartiteWithParts_turanGraph`,
  `isCompleteMultipartiteWithParts_completeEquipartiteGraph`,
  `isCompleteMultipartiteWithParts_zero_iff_isEmpty`,
  `not_isCompleteMultipartiteWithParts_zero_of_nonempty`, `IsCompleteMultipartiteWithMinPart`,
  `isCompleteMultipartiteWithMinPart_def`,
  `IsCompleteMultipartiteWithMinPart.isCompleteMultipartiteWithParts`,
  `IsCompleteMultipartiteWithMinPart.mono`, `isCompleteMultipartiteWithMinPart_congr`,
  `isCompleteMultipartiteWithMinPart_completeEquipartiteGraph`,
  `isCompleteMultipartiteWithMinPart_turanGraph`.
- **Graph partitions & suitability**: `GraphPartition`, `GraphPartition.ext_allowed`,
  `GraphPartition.ofAllowed`, `GraphPartition.isGraphClass_forbidden`,
  `GraphPartition.allowed_congr`, `GraphPartition.forbidden_congr`,
  `GraphPartition.HasAllowedGraph`, `GraphPartition.hasAllowedGraph_iff_exists`,
  `GraphPartition.IsMonotone`, `GraphPartition.IsHereditary`,
  `GraphPartition.isHereditary_iff_induce`, `GraphPartition.IsHereditary.of_isHereditaryGraphClass`,
  `GraphPartition.IsMonotone.isHereditary`, `GraphPartition.IsSuitableAt`,
  `GraphPartition.IsSuitable`, `not_isSuitable_empty_hereditary`,
  `GraphPartition.IsHereditary.isSuitable`,
  `GraphPartition.IsHereditary.allowed_completeMultipartite_of_isSuitableAt`.
- **Extra structure & abstract chromatic number**: `ExtraStructureFamily`,
  `ExtraStructureFamily.iso_transport`, `IsExtraFree`, `correspondingPartition`,
  `isMonotone_correspondingPartition`, `GraphPartition.abstractChromaticNumber`,
  `GraphPartition.IsSuitableAt.unique`, `GraphPartition.IsSuitableAt.not_eventually_top`,
  `GraphPartition.abstractChromaticNumber_eq_top_iff`,
  `GraphPartition.IsSuitableAt.abstractChromaticNumber_eq`,
  `GraphPartition.IsSuitable.abstractChromaticNumber_eq_coe_iff`, `extraAbstractChromaticNumber`.
- **Turán-type functions & `k`-ESS transfer**: `GraphParameter`, `GraphParameter.apply_congr`,
  `turanTypeFun`, `le_turanTypeFun`, `le_turanTypeFun_of_card_eq`, `exists_eq_turanTypeFun`,
  `familyTuranTypeFun`, `partitionTuranFun`, `le_partitionTuranFun`,
  `le_partitionTuranFun_of_card_eq`, `exists_eq_partitionTuranFun`,
  `partitionTuranFun_eq_familyTuranTypeFun_of_isMonotone`, `eventually_partitionTuranFun_eq_top`,
  `GraphParameter.IsWeaklyESS`, `GraphParameter.IsStronglyESS`, `GraphParameter.IsWeaklyESSWrt`,
  `GraphParameter.IsStronglyESSWrt`, `GraphParameter.IsStronglyESS.isWeaklyESS`,
  `GraphParameter.IsWeaklyESS.two_le`, `GraphParameter.IsStronglyESS.two_le`,
  `GraphParameter.IsStronglyESS.wrt_of_isSuitable`, `exists_counterexample_weaklyESS_suitable`,
  `GraphParameter.IsWeaklyESS.wrt_of_isHereditary`,
  `GraphParameter.IsWeaklyESS.wrt_of_isSuitable_of_minPart`, `edgeCountParameter`,
  `not_isWeaklyESS_edgeCountParameter_two`, `not_isStronglyESS_edgeCountParameter_two`,
  `isStronglyESS_edgeCountParameter`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 99–106 (`Definition 1.1`): `GraphPartition`, `IsMonotone`, `IsHereditary`,
  `IsMonotone.isHereditary`, `IsSuitableAt`, `IsSuitable`.
- Lines 108–116 (`Lemma 1.2`): `not_isSuitable_empty_hereditary`, `IsHereditary.isSuitable`,
  `IsHereditary.allowed_completeMultipartite_of_isSuitableAt`.
- Lines 118–128 (`Definition 1.3`): `ExtraStructureFamily`, `IsExtraFree`,
  `correspondingPartition`, `isMonotone_correspondingPartition`, `abstractChromaticNumber`,
  `IsSuitableAt.unique`, `abstractChromaticNumber_eq_top_iff`,
  `IsSuitable.abstractChromaticNumber_eq_coe_iff`, `extraAbstractChromaticNumber`.
- Lines 134–158 (`Definition 1.4`, `Theorem 1.1`): `GraphParameter`, `turanTypeFun`,
  `familyTuranTypeFun`, `partitionTuranFun`,
  `partitionTuranFun_eq_familyTuranTypeFun_of_isMonotone`, `IsWeaklyESS`, `IsStronglyESS`,
  `IsWeaklyESSWrt`, `IsStronglyESSWrt`, `eventually_partitionTuranFun_eq_top`,
  `IsStronglyESS.wrt_of_isSuitable`, `exists_counterexample_weaklyESS_suitable`,
  `IsWeaklyESS.wrt_of_isHereditary`, `IsWeaklyESS.wrt_of_isSuitable_of_minPart`.
- Section 3 line 232: `edgeCountParameter`, `not_isWeaklyESS_edgeCountParameter_two`,
  `not_isStronglyESS_edgeCountParameter_two`, `isStronglyESS_edgeCountParameter`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics SimpleGraph

/-! ### 1. Complete Multipartite Predicates -/

section CompleteMultipartite

/-- A graph `G` is **complete `r`-partite** (allowing empty parts) if it is isomorphic to a
`completeMultipartiteGraph` over `Fin r` with finite parts. -/
@[expose]
def IsCompleteMultipartiteWithParts (r : ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)), Nonempty (G ≃g completeMultipartiteGraph V)

lemma isCompleteMultipartiteWithParts_def (r : ℕ) {W : Type*} (G : SimpleGraph W) :
    IsCompleteMultipartiteWithParts r G ↔ ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
      Nonempty (G ≃g completeMultipartiteGraph V) := Iff.rfl

/-- Isomorphism invariance of `IsCompleteMultipartiteWithParts`. -/
lemma isCompleteMultipartiteWithParts_congr {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) (r : ℕ) :
    IsCompleteMultipartiteWithParts r G₁ ↔ IsCompleteMultipartiteWithParts r G₂ :=
  ⟨fun ⟨V, _, ⟨f⟩⟩ ↦ ⟨V, inferInstance, ⟨e.symm.trans f⟩⟩,
    fun ⟨V, _, ⟨f⟩⟩ ↦ ⟨V, inferInstance, ⟨e.trans f⟩⟩⟩

private lemma isCompleteMultipartiteWithParts_of_coloring_iff {W : Type*} [Finite W]
    {r : ℕ} {G : SimpleGraph W} (g : W → Fin r) (hg : ∀ u v : W, G.Adj u v ↔ g u ≠ g v) :
    IsCompleteMultipartiteWithParts r G := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let V : Fin r → Type := fun i ↦ Fin (Fintype.card {w : W // g w = i})
  let eqv : W ≃ Σ i : Fin r, V i := (Equiv.sigmaFiberEquiv g).symm.trans
    (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin {w : W // g w = i})
  refine ⟨V, fun _ ↦ inferInstance, ⟨eqv, fun {u v} ↦ ?_⟩⟩
  simp only [comap_adj, top_adj, ne_eq, eqv, Equiv.trans_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_symm_apply_fst]
  exact (hg u v).symm

/-- A finite graph is complete `r`-partite (allowing empty parts) if and only if it is complete
multipartite and `r`-colorable. -/
theorem isCompleteMultipartiteWithParts_iff {W : Type*} [Finite W] (r : ℕ) (G : SimpleGraph W) :
    IsCompleteMultipartiteWithParts r G ↔ G.IsCompleteMultipartite ∧ G.Colorable r := by
  classical
  refine ⟨fun ⟨V, _, ⟨e⟩⟩ ↦
    ⟨(completeMultipartiteGraph.isCompleteMultipartite V).comap e.toEmbedding,
      by simpa using (completeMultipartiteGraph.colorable V).of_hom e.toHom⟩,
    fun ⟨hcm, ⟨C⟩⟩ ↦ ?_⟩
  let f : Quotient hcm.setoid → Fin r := fun q ↦ C q.out
  have hf : Function.Injective f := fun q₁ q₂ hq ↦ by
    by_contra hne
    have hnotrel : ¬ hcm.setoid.r q₁.out q₂.out := fun hr ↦
      hne ((Quotient.out_eq q₁).symm.trans ((Quotient.eq.mpr hr).trans (Quotient.out_eq q₂)))
    exact C.valid (not_not.mp hnotrel) hq
  refine isCompleteMultipartiteWithParts_of_coloring_iff
    (fun w ↦ f (Quotient.mk hcm.setoid w)) fun u v ↦ ?_
  rw [ne_eq, hf.eq_iff, Quotient.eq]
  exact not_not.symm

/-- Every finite complete `r`-partite graph is an induced subgraph of `completeEquipartiteGraph r M`
whenever `M` is at least the number of vertices. -/
theorem IsCompleteMultipartiteWithParts.isIndContained_completeEquipartiteGraph
    {W : Type*} [Fintype W] {r M : ℕ} {G : SimpleGraph W}
    (hG : IsCompleteMultipartiteWithParts r G) (hM : Fintype.card W ≤ M) :
    G ⊴ completeEquipartiteGraph r M := by
  obtain ⟨V, _, ⟨e⟩⟩ := hG
  have hle : ∀ i : Fin r, Fintype.card (V i) ≤ Fintype.card (Fin M) := fun i ↦ by
    rw [Fintype.card_fin]
    have h1 : Fintype.card (V i) ≤ Fintype.card (Σ j : Fin r, V j) := by
      rw [Fintype.card_sigma]
      exact Finset.single_le_sum (f := fun j ↦ Fintype.card (V j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact h1.trans (by rw [← Fintype.card_congr e.toEquiv]; exact hM)
  let ι : ∀ i : Fin r, V i ↪ Fin M := fun i ↦ (Function.Embedding.nonempty_of_card_le (hle i)).some
  let emb : completeMultipartiteGraph V ↪g completeEquipartiteGraph r M :=
    { toFun := fun x ↦ (x.1, ι x.1 x.2)
      inj' := fun ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, hv⟩ := h
        exact congrArg (Sigma.mk i₁) ((ι i₁).injective hv)
      map_rel_iff' := fun {a b} ↦ Iff.rfl }
  exact ⟨emb.comp e.toEmbedding⟩

/-- For `1 ≤ r`, the Turán graph `turanGraph n r` is complete `r`-partite. -/
theorem isCompleteMultipartiteWithParts_turanGraph (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    IsCompleteMultipartiteWithParts r (turanGraph n r) := by
  rw [isCompleteMultipartiteWithParts_iff]
  have hnz : NeZero r := ⟨by omega⟩
  exact ⟨⟨fun _ _ _ h1 h2 ↦ by simp only [turanGraph_adj, not_not] at h1 h2 ⊢; exact h1.trans h2⟩,
    Colorable.turanGraph n r⟩

/-- `completeEquipartiteGraph r m` is complete `r`-partite. -/
theorem isCompleteMultipartiteWithParts_completeEquipartiteGraph (r m : ℕ) :
    IsCompleteMultipartiteWithParts r (completeEquipartiteGraph r m) :=
  ⟨fun _ ↦ Fin m, fun _ ↦ inferInstance, ⟨completeEquipartiteGraph.completeMultipartiteGraph⟩⟩

/-- A graph is complete `0`-partite if and only if its vertex type is empty. -/
theorem isCompleteMultipartiteWithParts_zero_iff_isEmpty {W : Type*} (G : SimpleGraph W) :
    IsCompleteMultipartiteWithParts 0 G ↔ IsEmpty W :=
  ⟨fun ⟨_, _, ⟨e⟩⟩ ↦ ⟨fun w ↦ (e w).1.elim0⟩, fun _ ↦
    ⟨Fin.elim0, fun i ↦ i.elim0, ⟨⟨Equiv.equivOfIsEmpty W _, fun {a} ↦ isEmptyElim a⟩⟩⟩⟩

/-- No nonempty graph is complete `0`-partite. -/
theorem not_isCompleteMultipartiteWithParts_zero_of_nonempty {W : Type*} [Nonempty W]
    (G : SimpleGraph W) : ¬ IsCompleteMultipartiteWithParts 0 G :=
  (isCompleteMultipartiteWithParts_zero_iff_isEmpty G).not.mpr (not_isEmpty_of_nonempty W)

/-- A graph `G` is **complete `r`-partite with minimum part size `m`** if it is isomorphic to a
`completeMultipartiteGraph` over `Fin r` whose parts are finite and each of size at least `m`. -/
@[expose]
def IsCompleteMultipartiteWithMinPart (r m : ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
    (∀ i, m ≤ Fintype.card (V i)) ∧ Nonempty (G ≃g completeMultipartiteGraph V)

lemma isCompleteMultipartiteWithMinPart_def (r m : ℕ) {W : Type*} (G : SimpleGraph W) :
    IsCompleteMultipartiteWithMinPart r m G ↔ ∃ (V : Fin r → Type) (_ : ∀ i, Fintype (V i)),
      (∀ i, m ≤ Fintype.card (V i)) ∧ Nonempty (G ≃g completeMultipartiteGraph V) := Iff.rfl

/-- A complete `r`-partite graph with minimum part size `m` is complete `r`-partite. -/
lemma IsCompleteMultipartiteWithMinPart.isCompleteMultipartiteWithParts {r m : ℕ}
    {W : Type*} {G : SimpleGraph W} (h : IsCompleteMultipartiteWithMinPart r m G) :
    IsCompleteMultipartiteWithParts r G := let ⟨V, _, _, e⟩ := h; ⟨V, inferInstance, e⟩

/-- Downward monotonicity of `IsCompleteMultipartiteWithMinPart` in the minimum part size `m`. -/
lemma IsCompleteMultipartiteWithMinPart.mono {r m m' : ℕ} {W : Type*} {G : SimpleGraph W}
    (h : IsCompleteMultipartiteWithMinPart r m G) (hm : m' ≤ m) :
    IsCompleteMultipartiteWithMinPart r m' G :=
  let ⟨V, _, hcard, e⟩ := h; ⟨V, inferInstance, fun i ↦ hm.trans (hcard i), e⟩

/-- Isomorphism invariance of `IsCompleteMultipartiteWithMinPart`. -/
lemma isCompleteMultipartiteWithMinPart_congr {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) (r m : ℕ) :
    IsCompleteMultipartiteWithMinPart r m G₁ ↔ IsCompleteMultipartiteWithMinPart r m G₂ :=
  ⟨fun ⟨V, _, hcard, ⟨f⟩⟩ ↦ ⟨V, inferInstance, hcard, ⟨e.symm.trans f⟩⟩,
    fun ⟨V, _, hcard, ⟨f⟩⟩ ↦ ⟨V, inferInstance, hcard, ⟨e.trans f⟩⟩⟩

private lemma completeEquipartiteGraph_isIndContained_of_minPart {r m : ℕ}
    {W : Type*} {G : SimpleGraph W} (h : IsCompleteMultipartiteWithMinPart r m G) :
    completeEquipartiteGraph r m ⊴ G := by
  obtain ⟨V, _, hcard, ⟨e⟩⟩ := h
  let ι : ∀ i : Fin r, Fin m ↪ V i := fun i ↦
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard i)).some
  exact ⟨e.symm.toEmbedding.comp
    { toFun := fun x ↦ ⟨x.1, ι x.1 x.2⟩
      inj' := fun (i₁, j₁) (i₂, j₂) heq ↦ by
        simp only [Sigma.mk.inj_iff] at heq; obtain ⟨rfl, hj⟩ := heq
        exact Prod.ext rfl ((ι i₁).injective (eq_of_heq hj))
      map_rel_iff' := fun {a b} ↦ Iff.rfl }⟩

/-- `completeEquipartiteGraph r m` is complete `r`-partite with minimum part size `m`. -/
theorem isCompleteMultipartiteWithMinPart_completeEquipartiteGraph (r m : ℕ) :
    IsCompleteMultipartiteWithMinPart r m (completeEquipartiteGraph r m) :=
  ⟨fun _ ↦ Fin m, fun _ ↦ inferInstance, fun _ ↦ (Fintype.card_fin m).ge,
    ⟨completeEquipartiteGraph.completeMultipartiteGraph⟩⟩

/-- For `1 ≤ r` and `r * m ≤ n`, `turanGraph n r` is complete `r`-partite with minimum part size
at least `m`. -/
theorem isCompleteMultipartiteWithMinPart_turanGraph {n r m : ℕ} (hr : 1 ≤ r)
    (hrm : r * m ≤ n) : IsCompleteMultipartiteWithMinPart r m (turanGraph n r) := by
  let g : Fin n → Fin r := fun v ↦ ⟨v.1 % r, Nat.mod_lt v.1 hr⟩
  let V : Fin r → Type := fun i ↦ Fin (Fintype.card {v : Fin n // g v = i})
  let eqv : Fin n ≃ Σ i : Fin r, V i := (Equiv.sigmaFiberEquiv g).symm.trans
    (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin {v : Fin n // g v = i})
  refine ⟨V, fun _ ↦ inferInstance, fun i ↦ ?_, ⟨eqv, fun {u v} ↦ ?_⟩⟩
  · have hlt : ∀ j : Fin m, j.1 * r + i.1 < n := fun j ↦ by
      calc j.1 * r + i.1 < j.1 * r + r := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * r := by rw [Nat.add_mul, one_mul]
        _ ≤ m * r := Nat.mul_le_mul_right r j.2
        _ ≤ n := by rw [Nat.mul_comm]; exact hrm
    let φ : Fin m → {v : Fin n // g v = i} := fun j ↦ ⟨⟨j.1 * r + i.1, hlt j⟩, Fin.ext (by
      change (j.1 * r + i.1) % r = i.1
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2])⟩
    have hφ : Function.Injective φ := fun j₁ j₂ heq ↦ Fin.ext <|
      Nat.mul_right_cancel hr (Nat.add_right_cancel (congrArg Fin.val (congrArg Subtype.val heq)))
    simpa [V] using Fintype.card_le_of_injective φ hφ
  · simp only [comap_adj, top_adj, ne_eq, eqv, Equiv.trans_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_symm_apply_fst]
    exact Fin.ext_iff.ne

end CompleteMultipartite

/-! ### 2. Graph Partitions and Turán-Suitability -/

section GraphPartitions

/-- Bundled vertex type and simple graph on `Type`. -/
abbrev GraphObj : Type 1 := Σ V : Type, SimpleGraph V

/-- A partition `(allowed, forbidden)` of simple graphs into two isomorphism-closed complementary
classes. -/
structure GraphPartition where
  /-- The set of allowed graphs. -/
  allowedSet : Set GraphObj
  /-- The set of forbidden graphs. -/
  forbiddenSet : Set GraphObj
  /-- Closure of `allowed` under graph isomorphism. -/
  isGraphClass_allowed : IsGraphClass (fun ⦃V⦄ G ↦ ⟨V, G⟩ ∈ allowedSet)
  /-- Complementarity: a graph is forbidden if and only if it is not allowed. -/
  forbidden_iff' : ∀ ⦃V : Type⦄ (G : SimpleGraph V),
    ⟨V, G⟩ ∈ forbiddenSet ↔ ⟨V, G⟩ ∉ allowedSet

namespace GraphPartition

/-- The class of allowed graphs of a `GraphPartition`. -/
@[expose]
def allowed (P : GraphPartition) : GraphClass := fun ⦃V⦄ G ↦ ⟨V, G⟩ ∈ P.allowedSet

/-- The class of forbidden graphs of a `GraphPartition`. -/
@[expose]
def forbidden (P : GraphPartition) : GraphClass := fun ⦃V⦄ G ↦ ⟨V, G⟩ ∈ P.forbiddenSet

/-- Complementarity: a graph is forbidden if and only if it is not allowed. -/
lemma forbidden_iff (P : GraphPartition) {V : Type} (G : SimpleGraph V) :
    P.forbidden G ↔ ¬ P.allowed G := P.forbidden_iff' G

/-- Two `GraphPartition`s with the same `allowed` class are equal. -/
lemma ext_allowed {P₁ P₂ : GraphPartition} (h : P₁.allowed = P₂.allowed) : P₁ = P₂ := by
  have ha : P₁.allowedSet = P₂.allowedSet := by
    ext ⟨V, G⟩; exact iff_of_eq (congrFun (congrFun h V) G)
  have hf : P₁.forbiddenSet = P₂.forbiddenSet := by
    ext ⟨V, G⟩
    exact (P₁.forbidden_iff G).trans ((not_congr (iff_of_eq (congrFun (congrFun h V) G))).trans
      (P₂.forbidden_iff G).symm)
  cases P₁; cases P₂; subst ha hf; rfl

/-- Construct a `GraphPartition` from an isomorphism-closed allowed class `A` and its
complement `A.compl`. -/
@[expose]
def ofAllowed (A : GraphClass) (hA : IsGraphClass A) : GraphPartition where
  allowedSet := {p | A p.2}
  forbiddenSet := {p | A.compl p.2}
  isGraphClass_allowed := hA
  forbidden_iff' := fun _ _ ↦ Iff.rfl

@[simp, grind =] lemma ofAllowed_allowed (A : GraphClass) (hA : IsGraphClass A) :
    (ofAllowed A hA).allowed = A := rfl
@[simp, grind =] lemma ofAllowed_forbidden (A : GraphClass) (hA : IsGraphClass A) :
    (ofAllowed A hA).forbidden = A.compl := rfl
@[simp, grind =] lemma forbidden_iff_not_allowed (P : GraphPartition) {V : Type}
    (G : SimpleGraph V) : P.forbidden G ↔ ¬ P.allowed G := P.forbidden_iff G

/-- The `forbidden` class of a `GraphPartition` is closed under graph isomorphism. -/
lemma isGraphClass_forbidden (P : GraphPartition) : IsGraphClass P.forbidden :=
  fun _ _ _ _ e hG ↦ (P.forbidden_iff_not_allowed _).mpr fun hH ↦
    (P.forbidden_iff_not_allowed _).mp hG (P.isGraphClass_allowed e.symm hH)

/-- Isomorphism invariance of `P.allowed`. -/
lemma allowed_congr (P : GraphPartition) {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : P.allowed G ↔ P.allowed H := P.isGraphClass_allowed.of_iso_iff e

/-- Isomorphism invariance of `P.forbidden`. -/
lemma forbidden_congr (P : GraphPartition) {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : P.forbidden G ↔ P.forbidden H := P.isGraphClass_forbidden.of_iso_iff e

/-- A `GraphPartition` has at least one finite allowed graph. -/
@[expose]
def HasAllowedGraph (P : GraphPartition) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), P.allowed G

lemma hasAllowedGraph_def (P : GraphPartition) :
    P.HasAllowedGraph ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), P.allowed G := by rfl

/-- `P.HasAllowedGraph` holds if and only if some finite graph belongs to `P.allowed`. -/
theorem hasAllowedGraph_iff_exists (P : GraphPartition) :
    P.HasAllowedGraph ↔ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), P.allowed G :=
  ⟨fun ⟨n, G, hG⟩ ↦ ⟨Fin n, inferInstance, G, hG⟩, fun ⟨V, _, G, hG⟩ ↦
    let e := Fintype.equivFin V
    ⟨Fintype.card V, G.map e, (P.allowed_congr (Iso.map e G)).mp hG⟩⟩

/-- A `GraphPartition` is **monotone** if every subgraph of an allowed finite graph is allowed. -/
@[expose]
def IsMonotone (P : GraphPartition) : Prop :=
  ∀ ⦃V W : Type⦄ [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    H ⊑ G → P.allowed G → P.allowed H

lemma isMonotone_def (P : GraphPartition) : P.IsMonotone ↔ ∀ ⦃V W : Type⦄ [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}, H ⊑ G → P.allowed G → P.allowed H := by rfl

/-- A `GraphPartition` is **hereditary** if every induced subgraph of an allowed finite graph is
allowed. -/
@[expose]
def IsHereditary (P : GraphPartition) : Prop :=
  ∀ ⦃V W : Type⦄ [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    H ⊴ G → P.allowed G → P.allowed H

lemma isHereditary_def (P : GraphPartition) :
    P.IsHereditary ↔ ∀ ⦃V W : Type⦄ [Fintype V] [Fintype W] {G : SimpleGraph V}
      {H : SimpleGraph W}, H ⊴ G → P.allowed G → P.allowed H := by rfl

/-- On finite graphs, `P.IsHereditary` is equivalent to closure under `SimpleGraph.induce`. -/
theorem isHereditary_iff_induce (P : GraphPartition) :
    P.IsHereditary ↔ ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) (s : Set V),
      P.allowed G → P.allowed (G.induce s) := by
  classical
  refine ⟨fun hP V _ G s hG ↦ hP (Embedding.induce s).isIndContained hG,
    fun hind V W _ _ G H h hG ↦ ?_⟩
  obtain ⟨s, ⟨e⟩⟩ := isIndContained_iff_exists_iso_induce.mp h
  exact (P.allowed_congr e).mpr (hind G s hG)

/-- A partition whose `allowed` class is a `IsHereditaryGraphClass` is hereditary. -/
lemma IsHereditary.of_isHereditaryGraphClass {P : GraphPartition}
    (hP : IsHereditaryGraphClass P.allowed) : P.IsHereditary :=
  fun _ _ _ _ _ _ hsub hG ↦ hP.of_isIndContained hsub hG

/-- Every monotone `GraphPartition` is hereditary. -/
theorem IsMonotone.isHereditary {P : GraphPartition} (hP : P.IsMonotone) : P.IsHereditary :=
  fun _ _ _ _ _ _ hsub hG ↦ hP hsub.isContained hG

/-- `P.IsSuitableAt k` asserts that `1 ≤ k`, every complete `(k - 1)`-partite graph with
sufficiently large parts is allowed, and for sufficiently large `n`, no allowed finite graph
contains `turanGraph n k`. -/
@[expose]
def IsSuitableAt (P : GraphPartition) (k : ℕ) : Prop :=
  1 ≤ k ∧ (∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
    IsCompleteMultipartiteWithMinPart (k - 1) n G → P.allowed G) ∧
  (∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
    P.allowed G → (turanGraph n k).Free G)

lemma isSuitableAt_def (P : GraphPartition) (k : ℕ) :
    P.IsSuitableAt k ↔ 1 ≤ k ∧ (∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
      IsCompleteMultipartiteWithMinPart (k - 1) n G → P.allowed G) ∧
    (∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
      P.allowed G → (turanGraph n k).Free G) := by rfl

/-- A `GraphPartition` is **Turán-suitable** if either every sufficiently large complete graph is
allowed, or `P.IsSuitableAt k` holds for some `k`. -/
@[expose]
def IsSuitable (P : GraphPartition) : Prop :=
  (∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n))) ∨ ∃ k : ℕ, P.IsSuitableAt k

lemma isSuitable_def (P : GraphPartition) : P.IsSuitable ↔
    (∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n))) ∨ ∃ k : ℕ, P.IsSuitableAt k := by rfl

end GraphPartition

/-- Sharpness witness showing that a hereditary `GraphPartition` with no allowed graphs is not
suitable. -/
theorem not_isSuitable_empty_hereditary :
    (GraphPartition.ofAllowed (fun ⦃_⦄ _ ↦ False) (fun _ _ _ _ _ h ↦ h)).IsHereditary ∧
      ¬ (GraphPartition.ofAllowed (fun ⦃_⦄ _ ↦ False) (fun _ _ _ _ _ h ↦ h)).IsSuitable := by
  refine ⟨fun _ _ _ _ _ _ _ h ↦ h, ?_⟩
  rintro (htop | ⟨k, _, hpart, _⟩)
  · obtain ⟨n, hn⟩ := eventually_atTop.mp htop; exact hn n le_rfl
  · obtain ⟨n, hn⟩ := eventually_atTop.mp hpart
    exact hn n le_rfl (completeEquipartiteGraph (k - 1) n)
      (isCompleteMultipartiteWithMinPart_completeEquipartiteGraph (k - 1) n)

private lemma top_isIndContained_top_of_le {m n : ℕ} (h : m ≤ n) :
    (⊤ : SimpleGraph (Fin m)) ⊴ (⊤ : SimpleGraph (Fin n)) :=
  top_isIndContained_top_iff.mpr ⟨Fin.castLEEmb h⟩

private lemma top_isIndContained_turanGraph {n r : ℕ} (hrn : r ≤ n) :
    (⊤ : SimpleGraph (Fin r)) ⊴ turanGraph n r :=
  ⟨⟨Fin.castLEEmb hrn, fun {a b} ↦ by
    dsimp; simp only [turanGraph_adj, Fin.val_castLE,
      Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2, top_adj, ne_eq, Fin.ext_iff]⟩⟩

private lemma completeEquipartiteGraph_mono_part {r m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    completeEquipartiteGraph r m₁ ⊴ completeEquipartiteGraph r m₂ :=
  ⟨{ toFun := fun x ↦ (x.1, Fin.castLE h x.2)
     inj' := fun (i₁, j₁) (i₂, j₂) heq ↦ by
       simp only [Prod.mk.injEq, Fin.castLE_inj] at heq; exact Prod.ext heq.1 heq.2
     map_rel_iff' := fun {a b} ↦ Iff.rfl }⟩

private lemma exists_indep_or_clique_of_ramsey {V : Type*} (G : SimpleGraph V)
    {M : ℕ} (f : Fin (cliqueRamsey M M) ↪ V) :
    ((⊤ : SimpleGraph (Fin M)) ⊴ G) ∨
      ∃ ι : Fin M ↪ Fin (cliqueRamsey M M), ∀ a b : Fin M, ¬ G.Adj (f (ι a)) (f (ι b)) := by
  classical
  let H : SimpleGraph (Fin (cliqueRamsey M M)) := G.comap f
  have hHG : H ⊴ G := ⟨⟨f, by simp [H]⟩⟩
  rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey M M) H.toTopEdgeLabeling with
    h0 | h1
  · rw [toTopEdgeLabeling_labelGraph_compl] at h0
    have hbot : (⊥ : SimpleGraph (Fin M)) ⊴ H := by
      rw [← compl_isIndContained_compl, compl_bot]
      exact top_isIndContained_iff_top_isContained.mpr h0
    obtain ⟨g⟩ := hbot
    exact Or.inr ⟨g.toEmbedding, fun a b hadj ↦ (g.map_rel_iff.mp (hadj : H.Adj (g a) (g b))).elim⟩
  · rw [toTopEdgeLabeling_labelGraph] at h1
    exact Or.inl ((top_isIndContained_iff_top_isContained.mpr h1).trans hHG)

/-- Every hereditary `GraphPartition` admitting at least one finite allowed graph is
Turán-suitable. -/
theorem GraphPartition.IsHereditary.isSuitable {P : GraphPartition}
    (hP : P.IsHereditary) (hne : P.HasAllowedGraph) : P.IsSuitable := by
  by_cases htop : ∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n))
  · exact Or.inl htop
  · refine Or.inr ?_
    obtain ⟨_, G₀, hG₀⟩ := hne
    have hbot0 : P.allowed (⊥ : SimpleGraph (Fin 0)) := hP IsIndContained.of_isEmpty hG₀
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ¬ P.allowed (⊤ : SimpleGraph (Fin m₀)) := by
      rw [eventually_atTop] at htop; push Not at htop
      obtain ⟨m₀, _, hm₀⟩ := htop 0; exact ⟨m₀, hm₀⟩
    let S : Set ℕ := {r : ℕ | ∀ n : ℕ, P.allowed (completeEquipartiteGraph r n)}
    have h0_mem : 0 ∈ S := fun _ ↦ hP IsIndContained.of_isEmpty hbot0
    have hbdd : ∀ r ∈ S, r < m₀ := fun r hr ↦ by
      by_contra! hm₀r
      have htop_r : (⊤ : SimpleGraph (Fin m₀)) ⊴ completeEquipartiteGraph r 1 :=
        (top_isIndContained_top_of_le hm₀r).trans
          ⟨⟨⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩, fun {a b} ↦ Iff.rfl⟩⟩
      exact hm₀ (hP htop_r (hr 1))
    let r₀ : ℕ := sSup S
    have hS_bdd : BddAbove S := ⟨m₀, fun r hr ↦ (hbdd r hr).le⟩
    have hr₀_mem : r₀ ∈ S := Nat.sSup_mem ⟨0, h0_mem⟩ hS_bdd
    have hr₀_succ_not : r₀ + 1 ∉ S := fun h ↦ by have := le_csSup hS_bdd h; omega
    dsimp [S] at hr₀_succ_not; push Not at hr₀_succ_not
    obtain ⟨m₁, hm₁⟩ := hr₀_succ_not
    let M : ℕ := max m₀ m₁
    have hM_top : ¬ P.allowed (⊤ : SimpleGraph (Fin M)) := fun h ↦
      hm₀ (hP (top_isIndContained_top_of_le (le_max_left m₀ m₁)) h)
    have hM_eq : ¬ P.allowed (completeEquipartiteGraph (r₀ + 1) M) := fun h ↦
      hm₁ (hP (completeEquipartiteGraph_mono_part (le_max_right m₀ m₁)) h)
    refine ⟨r₀ + 1, by omega, eventually_atTop.mpr ⟨0, fun n _ W _ G hG ↦ ?_⟩, ?_⟩
    · have hsub : G ⊴ completeEquipartiteGraph r₀ (Fintype.card W) := by
        simpa using hG.isCompleteMultipartiteWithParts.isIndContained_completeEquipartiteGraph
          le_rfl
      exact hP hsub (hr₀_mem (Fintype.card W))
    · let R := cliqueRamsey M M
      refine eventually_atTop.mpr ⟨(r₀ + 1) * R, fun n hn W _ G hG ⟨f⟩ ↦ ?_⟩
      obtain ⟨g₀⟩ := completeEquipartiteGraph_isIndContained_of_minPart
        (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)
      let f' : Copy (completeEquipartiteGraph (r₀ + 1) R) G := f.comp g₀.toCopy
      have hindep : ∀ i : Fin (r₀ + 1), ∃ ι : Fin M ↪ Fin R,
          ∀ a b : Fin M, ¬ G.Adj (f' (i, ι a)) (f' (i, ι b)) := fun i ↦ by
        let emb_i : Fin R ↪ W :=
          ⟨fun j ↦ f' (i, j), fun j₁ j₂ h ↦ (Prod.mk.inj (f'.injective h)).2⟩
        rcases exists_indep_or_clique_of_ramsey G emb_i with hcl | ⟨ι, hι⟩
        · exact False.elim (hM_top (hP hcl hG))
        · exact ⟨ι, hι⟩
      choose ι hι using hindep
      have hce_ind : completeEquipartiteGraph (r₀ + 1) M ⊴ G := by
        refine ⟨⟨⟨fun x ↦ f' (x.1, ι x.1 x.2), fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hxy ↦ ?_⟩, fun {x y} ↦ ?_⟩⟩
        · obtain ⟨rfl, hj⟩ := Prod.mk.inj (f'.injective hxy)
          exact Prod.ext rfl ((ι i₁).injective hj)
        · rcases x with ⟨i₁, a₁⟩; rcases y with ⟨i₂, a₂⟩
          simp only [completeEquipartiteGraph_adj]
          refine ⟨fun hadj ↦ ?_, fun hne ↦ f'.toHom.map_adj (by simp [hne])⟩
          by_contra heq; subst heq; exact hι i₁ a₁ a₂ hadj
      exact hM_eq (hP hce_ind hG)

/-- If a hereditary `GraphPartition` is suitable at `k`, then every finite complete
`(k - 1)`-partite graph (even with empty or small parts) is allowed. -/
theorem GraphPartition.IsHereditary.allowed_completeMultipartite_of_isSuitableAt
    {P : GraphPartition} (hP : P.IsHereditary) {k : ℕ} (hk : P.IsSuitableAt k)
    {W : Type} [Finite W] {G : SimpleGraph W}
    (hG : IsCompleteMultipartiteWithParts (k - 1) G) : P.allowed G := by
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hk.2.1
  let M : ℕ := max n₀ (Fintype.card W)
  exact hP (hG.isIndContained_completeEquipartiteGraph (le_max_right _ _))
    (hn₀ M (le_max_left n₀ _) (completeEquipartiteGraph (k - 1) M)
      (isCompleteMultipartiteWithMinPart_completeEquipartiteGraph (k - 1) M))

end GraphPartitions

/-! ### 3. Graphs with Extra Structure -/

section ExtraStructure

/-- Bundled vertex type, simple graph, and extra structure. -/
abbrev ExtraGraphObj (X : ∀ ⦃V : Type⦄, SimpleGraph V → Type) : Type 1 :=
  Σ (V : Type) (G : SimpleGraph V), X G

/-- A family `Q` of graphs with extra structure of type `X G`, equipped with a transitive
containment relation `lt` lifting graph containment `⊑` and satisfying the restriction property
under subgraph containment. -/
structure ExtraStructureFamily (X : ∀ ⦃V : Type⦄, SimpleGraph V → Type) where
  /-- Membership set of `(G, x)` in the family. -/
  inFamilySet : Set (ExtraGraphObj X)
  /-- Containment relation `<` on pairs `(G, x)` with extra structure. -/
  ltSet : Set (ExtraGraphObj X × ExtraGraphObj X)
  /-- Transitivity of `<`. -/
  lt_trans' : ∀ ⦃U V W : Type⦄ {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {x : X F} {y : X G} {z : X H},
    (⟨U, F, x⟩, ⟨V, G, y⟩) ∈ ltSet → (⟨V, G, y⟩, ⟨W, H, z⟩) ∈ ltSet →
      (⟨U, F, x⟩, ⟨W, H, z⟩) ∈ ltSet
  /-- Underlying graph containment induced by `<`. -/
  isContained_of_lt' : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    {x : X G} {x' : X G'}, (⟨V, G, x⟩, ⟨W, G', x'⟩) ∈ ltSet → G ⊑ G'
  /-- Restriction: every subgraph `G'` of `G` admits a restricted structure `x'` in the family
  satisfying `(G', x') < (G, x)`. -/
  exists_lt_of_isContained' : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    (x : X G), ⟨V, G, x⟩ ∈ inFamilySet → G' ⊑ G →
      ∃ x' : X G', ⟨W, G', x'⟩ ∈ inFamilySet ∧ (⟨W, G', x'⟩, ⟨V, G, x⟩) ∈ ltSet

/-- Membership predicate `(G, x) ∈ Q` for an `ExtraStructureFamily`. -/
@[expose]
def ExtraStructureFamily.inFamily {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) ⦃V : Type⦄ (G : SimpleGraph V) (x : X G) : Prop :=
  ⟨V, G, x⟩ ∈ Q.inFamilySet

/-- Containment relation `(G, x) < (G', x')` for an `ExtraStructureFamily`. -/
@[expose]
def ExtraStructureFamily.lt {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    (x : X G) (y : X G') : Prop :=
  (⟨V, G, x⟩, ⟨W, G', y⟩) ∈ Q.ltSet

/-- Transitivity of `Q.lt`. -/
lemma ExtraStructureFamily.lt_trans {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) ⦃U V W : Type⦄ {F : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {x : X F} {y : X G} {z : X H}
    (h₁ : Q.lt x y) (h₂ : Q.lt y z) : Q.lt x z :=
  Q.lt_trans' h₁ h₂

/-- Underlying graph containment induced by `Q.lt`. -/
lemma ExtraStructureFamily.isContained_of_lt {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    {x : X G} {x' : X G'} (h : Q.lt x x') : G ⊑ G' :=
  Q.isContained_of_lt' h

/-- Subgraph restriction in `Q`. -/
lemma ExtraStructureFamily.exists_lt_of_isContained {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    (x : X G) (hx : Q.inFamily G x) (hsub : G' ⊑ G) :
    ∃ x' : X G', Q.inFamily G' x' ∧ Q.lt x' x :=
  Q.exists_lt_of_isContained' x hx hsub

/-- Isomorphism transport of extra structures derived from `exists_lt_of_isContained` and
`lt_trans`. -/
lemma ExtraStructureFamily.iso_transport {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (x : X G) (hx : Q.inFamily G x) :
    ∃ x' : X G', Q.inFamily G' x' ∧
      ∀ ⦃U : Type⦄ {F : SimpleGraph U} (y : X F), Q.lt y x' → Q.lt y x := by
  obtain ⟨x', hx'_fam, hx'_lt⟩ := Q.exists_lt_of_isContained x hx e.isContained'
  exact ⟨x', hx'_fam, fun _ _ y hy ↦ Q.lt_trans hy hx'_lt⟩

/-- A pair `(G, x)` is **`F₀`-free** if no pair `(F, y)` in `F₀ ∩ Q` satisfies `(F, y) < (G, x)`. -/
@[expose]
def IsExtraFree {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop)
    {V : Type} (G : SimpleGraph V) (x : X G) : Prop :=
  ∀ ⦃W : Type⦄ (F : SimpleGraph W) (y : X F), Q.inFamily F y → F₀ F y → ¬ Q.lt y x

lemma isExtraFree_def {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop)
    {V : Type} (G : SimpleGraph V) (x : X G) : IsExtraFree Q F₀ G x ↔
    ∀ ⦃W : Type⦄ (F : SimpleGraph W) (y : X F), Q.inFamily F y → F₀ F y → ¬ Q.lt y x := by rfl

/-- The `GraphPartition` associated with a forbidden family `F₀` of graphs with extra
structure: `G` is allowed iff there exists `x : X G` in `Q` such that `(G, x)` is `F₀`-free. -/
@[expose]
def correspondingPartition {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop) :
    GraphPartition :=
  GraphPartition.ofAllowed
    (fun ⦃V⦄ G ↦ ∃ x : X G, Q.inFamily G x ∧ IsExtraFree Q F₀ G x)
    (fun _ _ _ _ e ⟨x, hx_fam, hx_free⟩ ↦ by
      obtain ⟨x', hx'_fam, htr⟩ := Q.iso_transport e x hx_fam
      exact ⟨x', hx'_fam, fun _ F y hy_fam hy_F hy_lt ↦ hx_free F y hy_fam hy_F (htr y hy_lt)⟩)

@[simp, grind =] lemma correspondingPartition_allowed {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop)
    {V : Type} (G : SimpleGraph V) : (correspondingPartition Q F₀).allowed G ↔
      ∃ x : X G, Q.inFamily G x ∧ IsExtraFree Q F₀ G x := Iff.rfl

/-- The `GraphPartition` corresponding to any family `F₀` of forbidden graphs with extra
structure is monotone. -/
theorem isMonotone_correspondingPartition {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop) :
    (correspondingPartition Q F₀).IsMonotone := by
  intro V W _ _ G H hHG hG
  rw [correspondingPartition_allowed] at hG ⊢
  obtain ⟨x, hx_fam, hx_free⟩ := hG
  obtain ⟨x', hx'_fam, hx'_lt⟩ := Q.exists_lt_of_isContained x hx_fam hHG
  exact ⟨x', hx'_fam, fun _ F y hy_fam hy_F hy_lt ↦
    hx_free F y hy_fam hy_F (Q.lt_trans hy_lt hx'_lt)⟩

end ExtraStructure

/-! ### 4. Abstract Chromatic Number -/

section AbstractChromaticNumber

/-- The **abstract chromatic number** of a `GraphPartition`: `⊤` if sufficiently large complete
graphs are allowed, and otherwise the largest `k ≥ 1` such that all sufficiently large complete
`(k - 1)`-partite graphs are allowed. -/
@[expose]
noncomputable def GraphPartition.abstractChromaticNumber (P : GraphPartition) : ℕ∞ := by
  classical
  exact if ∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n)) then ⊤
    else Nat.cast (sSup {k : ℕ | 1 ≤ k ∧
      ∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
        IsCompleteMultipartiteWithMinPart (k - 1) n G → P.allowed G})

lemma GraphPartition.abstractChromaticNumber_def (P : GraphPartition) :
    P.abstractChromaticNumber = by
      classical
      exact if ∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n)) then ⊤
        else Nat.cast (sSup {k : ℕ | 1 ≤ k ∧
          ∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
            IsCompleteMultipartiteWithMinPart (k - 1) n G → P.allowed G}) := rfl

private lemma turanGraph_isContained_completeEquipartiteGraph {m k r : ℕ}
    (hk : 1 ≤ k) (hkr : k ≤ r) : turanGraph m k ⊑ completeEquipartiteGraph r m := by
  have hnz : NeZero k := ⟨by omega⟩
  let C : (turanGraph m k).Coloring (Fin r) :=
    (Embedding.completeGraph (Fin.castLEEmb hkr)).toHom.comp (Coloring.turanGraph m k)
  exact isContained_completeEquipartiteGraph_of_colorable C m fun c ↦
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin m)

private lemma not_allowed_turanGraph_of_suitableAt_le {P : GraphPartition} {k k' : ℕ}
    (hk : P.IsSuitableAt k) (hle : k < k')
    (hpart : ∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
      IsCompleteMultipartiteWithMinPart (k' - 1) n G → P.allowed G) : False := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hk.2.2
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp hpart
  let m := max n₁ n₂
  have hall : P.allowed (completeEquipartiteGraph (k' - 1) m) :=
    hn₂ m (le_max_right _ _) (completeEquipartiteGraph (k' - 1) m)
      (isCompleteMultipartiteWithMinPart_completeEquipartiteGraph (k' - 1) m)
  exact hn₁ m (le_max_left _ _) (completeEquipartiteGraph (k' - 1) m) hall
    (turanGraph_isContained_completeEquipartiteGraph hk.1 (by omega))

/-- If `P.IsSuitableAt k`, then `k` is unique. -/
theorem GraphPartition.IsSuitableAt.unique {P : GraphPartition} {k₁ k₂ : ℕ}
    (h₁ : P.IsSuitableAt k₁) (h₂ : P.IsSuitableAt k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (not_allowed_turanGraph_of_suitableAt_le h₁ hlt h₂.2.1)
  · rfl
  · exact False.elim (not_allowed_turanGraph_of_suitableAt_le h₂ hgt h₁.2.1)

/-- If `P.IsSuitableAt k`, then complete graphs `K_n` are not eventually allowed. -/
theorem GraphPartition.IsSuitableAt.not_eventually_top {P : GraphPartition} {k : ℕ}
    (hk : P.IsSuitableAt k) : ¬ ∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n)) := by
  intro htop
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hk.2.2
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp htop
  have hfree : (turanGraph n₁ k).Free (⊤ : SimpleGraph (Fin (max n₁ n₂))) :=
    hn₁ n₁ le_rfl (⊤ : SimpleGraph (Fin (max n₁ n₂))) (hn₂ _ (le_max_right _ _))
  exact hfree ⟨⟨Fin.castLEEmb (le_max_left n₁ n₂), fun {a b} hab ↦
    (Fin.castLEEmb (le_max_left n₁ n₂)).injective.ne ((turanGraph n₁ k).ne_of_adj hab)⟩,
    (Fin.castLEEmb (le_max_left n₁ n₂)).injective⟩

/-- `P.abstractChromaticNumber = ⊤` if and only if all sufficiently large complete graphs are
allowed. -/
theorem GraphPartition.abstractChromaticNumber_eq_top_iff (P : GraphPartition) :
    P.abstractChromaticNumber = ⊤ ↔ ∀ᶠ n in atTop, P.allowed (⊤ : SimpleGraph (Fin n)) := by
  classical
  rw [P.abstractChromaticNumber_def]
  split_ifs with htop
  · exact iff_of_true rfl htop
  · exact iff_of_false (ENat.natCast_ne_top _) htop

/-- If `P.IsSuitableAt k`, then `P.abstractChromaticNumber = k`. -/
theorem GraphPartition.IsSuitableAt.abstractChromaticNumber_eq {P : GraphPartition} {k : ℕ}
    (hk : P.IsSuitableAt k) : P.abstractChromaticNumber = (k : ℕ∞) := by
  classical
  rw [GraphPartition.abstractChromaticNumber_def]
  simp only [hk.not_eventually_top, ↓reduceIte]
  congr 1
  let S : Set ℕ := {j : ℕ | 1 ≤ j ∧
    ∀ᶠ n in atTop, ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W),
      IsCompleteMultipartiteWithMinPart (j - 1) n G → P.allowed G}
  exact IsGreatest.csSup_eq ⟨⟨hk.1, hk.2.1⟩, fun j hj ↦ by
    by_contra! hgt; exact not_allowed_turanGraph_of_suitableAt_le hk hgt hj.2⟩

/-- For any suitable partition `P`, `P.abstractChromaticNumber = k` if and only if
`P.IsSuitableAt k`. -/
theorem GraphPartition.IsSuitable.abstractChromaticNumber_eq_coe_iff {P : GraphPartition}
    (hP : P.IsSuitable) {k : ℕ} :
    P.abstractChromaticNumber = (k : ℕ∞) ↔ P.IsSuitableAt k := by
  refine ⟨fun hchi ↦ ?_, fun hk ↦ hk.abstractChromaticNumber_eq⟩
  rcases hP with htop | ⟨k₀, hk₀⟩
  · have : P.abstractChromaticNumber = ⊤ := P.abstractChromaticNumber_eq_top_iff.mpr htop
    rw [this] at hchi; exact False.elim (ENat.top_ne_natCast k hchi)
  · rw [hk₀.abstractChromaticNumber_eq] at hchi; exact Nat.cast_injective hchi ▸ hk₀

/-- The **abstract chromatic number** of a family `F₀` of forbidden graphs with extra structure,
defined as the abstract chromatic number of its corresponding partition. -/
@[expose]
noncomputable def extraAbstractChromaticNumber {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop) : ℕ∞ :=
  (correspondingPartition Q F₀).abstractChromaticNumber

lemma extraAbstractChromaticNumber_def {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) (F₀ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → Prop) :
    extraAbstractChromaticNumber Q F₀ = (correspondingPartition Q F₀).abstractChromaticNumber := rfl

end AbstractChromaticNumber

/-! ### 5. Turán-Type Functions, Weakly/Strongly `k`-ESS, and ESS Transfer -/

section TuranTypeAndESS

/-- A real-valued **graph parameter** on finite simple graphs that is invariant under graph
isomorphism. -/
@[ext]
structure GraphParameter where
  /-- Value assigned to each finite simple graph. -/
  toFun : ∀ ⦃V : Type⦄ [Fintype V], SimpleGraph V → ℝ
  /-- Invariance under graph isomorphism. -/
  congr_iso : ∀ ⦃V W : Type⦄ [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H → toFun G = toFun H

instance : CoeFun GraphParameter (fun _ ↦ ∀ ⦃V : Type⦄ [Fintype V], SimpleGraph V → ℝ) where
  coe h := h.toFun

/-- Evaluation of a `GraphParameter` constructed via record literal. -/
lemma GraphParameter.coe_mk (f : ∀ ⦃V : Type⦄ [Fintype V], SimpleGraph V → ℝ)
    (hf : ∀ ⦃V W : Type⦄ [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
      G ≃g H → f G = f H)
    {V : Type} [Fintype V] (G : SimpleGraph V) :
    ({ toFun := f, congr_iso := hf } : GraphParameter) G = f G := rfl

/-- Isomorphism invariance of a `GraphParameter`. -/
lemma GraphParameter.apply_congr (h : GraphParameter) {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : h G = h H := h.congr_iso e

private lemma finite_simpleGraph_fin (n : ℕ) : Finite (SimpleGraph (Fin n)) :=
  Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

private lemma bddAbove_image_fin (h : GraphParameter) (n : ℕ) (S : Set (SimpleGraph (Fin n))) :
    BddAbove ((fun G : SimpleGraph (Fin n) ↦ h G) '' S) :=
  let _ : Finite (SimpleGraph (Fin n)) := finite_simpleGraph_fin n
  ((Set.toFinite S).image (fun G : SimpleGraph (Fin n) ↦ h G)).bddAbove

/-- The Turán-type extremal function `g_h(n, F) = max {h(G) : G is n-vertex F-free}`. -/
@[expose]
noncomputable def turanTypeFun (h : GraphParameter) (n : ℕ) {W : Type*}
    (F : SimpleGraph W) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin n) ↦ h G) '' {G | F.Free G})

lemma turanTypeFun_def (h : GraphParameter) (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    turanTypeFun h n F = sSup ((fun G : SimpleGraph (Fin n) ↦ h G) '' {G | F.Free G}) := rfl

/-- Upper bound: any `F`-free graph on `Fin n` satisfies `h G ≤ turanTypeFun h n F`. -/
lemma le_turanTypeFun (h : GraphParameter) {n : ℕ} {W : Type*} {F : SimpleGraph W}
    {G : SimpleGraph (Fin n)} (hG : F.Free G) : h G ≤ turanTypeFun h n F :=
  le_csSup (bddAbove_image_fin h n _) ⟨G, hG, rfl⟩

/-- Upper bound on an arbitrary finite vertex type `V` with `Fintype.card V = n`. -/
lemma le_turanTypeFun_of_card_eq (h : GraphParameter) {V : Type} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) {W : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (hG : F.Free G) : h G ≤ turanTypeFun h n F := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc) := Iso.map _ G
  rw [h.apply_congr iso]; exact le_turanTypeFun h ((free_congr .refl iso).mp hG)

/-- Attainment of `turanTypeFun h n F` whenever `F` has at least one edge. -/
theorem exists_eq_turanTypeFun (h : GraphParameter) (n : ℕ) {W : Type*}
    {F : SimpleGraph W} (hF : F ≠ ⊥) :
    ∃ G : SimpleGraph (Fin n), F.Free G ∧ h G = turanTypeFun h n F := by
  let _ : Finite (SimpleGraph (Fin n)) := finite_simpleGraph_fin n
  let S : Set (SimpleGraph (Fin n)) := {G | F.Free G}
  have hne : ((fun G : SimpleGraph (Fin n) ↦ h G) '' S).Nonempty :=
    ⟨h (⊥ : SimpleGraph (Fin n)), ⊥, free_bot hF, rfl⟩
  exact hne.csSup_mem ((Set.toFinite S).image _)

/-- The family Turán-type function `g_h(n, ℱ) = max {h(G) : G is n-vertex ℱ-free}`. -/
@[expose]
noncomputable def familyTuranTypeFun (h : GraphParameter) (n : ℕ) (ℱ : GraphClass) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin n) ↦ h G) ''
    {G | ∀ ⦃W : Type⦄ (F : SimpleGraph W), ℱ F → F.Free G})

lemma familyTuranTypeFun_def (h : GraphParameter) (n : ℕ) (ℱ : GraphClass) :
    familyTuranTypeFun h n ℱ = sSup ((fun G : SimpleGraph (Fin n) ↦ h G) ''
      {G | ∀ ⦃W : Type⦄ (F : SimpleGraph W), ℱ F → F.Free G}) := rfl

/-- The partition Turán-type function `g_h(n, P) = max {h(G) : G is n-vertex in P.allowed}`. -/
@[expose]
noncomputable def partitionTuranFun (h : GraphParameter) (n : ℕ) (P : GraphPartition) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin n) ↦ h G) '' {G | P.allowed G})

lemma partitionTuranFun_def (h : GraphParameter) (n : ℕ) (P : GraphPartition) :
    partitionTuranFun h n P = sSup ((fun G : SimpleGraph (Fin n) ↦ h G) '' {G | P.allowed G}) :=
  rfl

/-- Upper bound: any allowed graph on `Fin n` satisfies `h G ≤ partitionTuranFun h n P`. -/
lemma le_partitionTuranFun (h : GraphParameter) {n : ℕ} {P : GraphPartition}
    {G : SimpleGraph (Fin n)} (hG : P.allowed G) : h G ≤ partitionTuranFun h n P :=
  le_csSup (bddAbove_image_fin h n _) ⟨G, hG, rfl⟩

/-- Upper bound on an arbitrary finite vertex type `V` with `Fintype.card V = n`. -/
lemma le_partitionTuranFun_of_card_eq (h : GraphParameter) {V : Type} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) {P : GraphPartition} {G : SimpleGraph V}
    (hG : P.allowed G) : h G ≤ partitionTuranFun h n P := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc) := Iso.map _ G
  rw [h.apply_congr iso]; exact le_partitionTuranFun h ((P.allowed_congr iso).mp hG)

/-- Attainment of `partitionTuranFun h n P` whenever some graph on `Fin n` is allowed. -/
theorem exists_eq_partitionTuranFun (h : GraphParameter) {n : ℕ} {P : GraphPartition}
    (hne : ∃ G : SimpleGraph (Fin n), P.allowed G) :
    ∃ G : SimpleGraph (Fin n), P.allowed G ∧ h G = partitionTuranFun h n P := by
  let _ : Finite (SimpleGraph (Fin n)) := finite_simpleGraph_fin n
  let S : Set (SimpleGraph (Fin n)) := {G | P.allowed G}
  obtain ⟨G₀, hG₀⟩ := hne
  have hS_ne : ((fun G : SimpleGraph (Fin n) ↦ h G) '' S).Nonempty := ⟨h G₀, G₀, hG₀, rfl⟩
  exact hS_ne.csSup_mem ((Set.toFinite S).image _)

/-- For a monotone partition `P`, `partitionTuranFun h n P = familyTuranTypeFun h n P.forbidden`. -/
theorem partitionTuranFun_eq_familyTuranTypeFun_of_isMonotone (h : GraphParameter) (n : ℕ)
    {P : GraphPartition} (hP : P.IsMonotone) :
    partitionTuranFun h n P = familyTuranTypeFun h n P.forbidden := by
  rw [partitionTuranFun_def, familyTuranTypeFun_def]
  congr 2; ext G
  refine ⟨fun hG W F hF ⟨f⟩ ↦ ?_, fun hfree ↦ ?_⟩
  · have : Finite W := Finite.of_injective f f.injective
    have : Fintype W := Fintype.ofFinite W
    exact (P.forbidden_iff F).mp hF (hP ⟨f⟩ hG)
  · by_contra hnot
    exact hfree G ((P.forbidden_iff G).mpr hnot) (IsContained.refl G)

/-- If `P.abstractChromaticNumber = ⊤` and `h` is eventually maximized on complete graphs, then
eventually `partitionTuranFun h n P = h (⊤ : SimpleGraph (Fin n))`. -/
theorem eventually_partitionTuranFun_eq_top {h : GraphParameter} {P : GraphPartition}
    (hChi : P.abstractChromaticNumber = ⊤)
    (hmax : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), h G ≤ h (⊤ : SimpleGraph (Fin n))) :
    ∀ᶠ n in atTop, partitionTuranFun h n P = h (⊤ : SimpleGraph (Fin n)) := by
  filter_upwards [P.abstractChromaticNumber_eq_top_iff.mp hChi, hmax] with n hn_top hn_max
  refine le_antisymm ?_ (le_partitionTuranFun h hn_top)
  rw [partitionTuranFun_def]
  refine csSup_le ⟨h ⊤, ⊤, hn_top, rfl⟩ ?_
  rintro _ ⟨G, _, rfl⟩; exact hn_max G

/-- A graph parameter `h` is **weakly `k`-ESS** if for every finite graph `F` of chromatic number
`k`, there is a sequence of `n`-vertex complete `(k - 1)`-partite graphs `T n` such that
`turanTypeFun h n F - h (T n) = o(h (T n))`. -/
@[expose]
def GraphParameter.IsWeaklyESS (h : GraphParameter) (k : ℕ) : Prop :=
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    ∃ T : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
      (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n))

lemma GraphParameter.isWeaklyESS_def (h : GraphParameter) (k : ℕ) :
    h.IsWeaklyESS k ↔ ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W),
      F.chromaticNumber = (k : ℕ∞) → ∃ T : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
        (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n)) := Iff.rfl

/-- A graph parameter `h` is **strongly `k`-ESS** if `turanGraph n (k - 1)` is eventually
complete `(k - 1)`-partite and for every finite graph `F` of chromatic number `k`,
`turanTypeFun h n F - h (turanGraph n (k - 1)) = o(h (turanGraph n (k - 1)))`. -/
@[expose]
def GraphParameter.IsStronglyESS (h : GraphParameter) (k : ℕ) : Prop :=
  (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (turanGraph n (k - 1))) ∧
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    (fun n ↦ turanTypeFun h n F - h (turanGraph n (k - 1))) =o[atTop]
      (fun n ↦ h (turanGraph n (k - 1)))

lemma GraphParameter.isStronglyESS_def (h : GraphParameter) (k : ℕ) :
    h.IsStronglyESS k ↔
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (turanGraph n (k - 1))) ∧
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        (fun n ↦ turanTypeFun h n F - h (turanGraph n (k - 1))) =o[atTop]
          (fun n ↦ h (turanGraph n (k - 1))) := Iff.rfl

/-- A graph parameter `h` is **weakly `k`-ESS with respect to `P`** if there is a sequence of
`n`-vertex complete `(k - 1)`-partite graphs `T n` with
`partitionTuranFun h n P - h (T n) = o(h (T n))`. -/
@[expose]
def GraphParameter.IsWeaklyESSWrt (h : GraphParameter) (k : ℕ) (P : GraphPartition) : Prop :=
  ∃ T : ∀ n, SimpleGraph (Fin n),
    (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
    (fun n ↦ partitionTuranFun h n P - h (T n)) =o[atTop] (fun n ↦ h (T n))

lemma GraphParameter.isWeaklyESSWrt_def (h : GraphParameter) (k : ℕ) (P : GraphPartition) :
    h.IsWeaklyESSWrt k P ↔ ∃ T : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
      (fun n ↦ partitionTuranFun h n P - h (T n)) =o[atTop] (fun n ↦ h (T n)) := by rfl

/-- A graph parameter `h` is **strongly `k`-ESS with respect to `P`** if `turanGraph n (k - 1)`
is eventually complete `(k - 1)`-partite and
`partitionTuranFun h n P - h (turanGraph n (k - 1)) = o(h (turanGraph n (k - 1)))`. -/
@[expose]
def GraphParameter.IsStronglyESSWrt (h : GraphParameter) (k : ℕ) (P : GraphPartition) : Prop :=
  (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (turanGraph n (k - 1))) ∧
  (fun n ↦ partitionTuranFun h n P - h (turanGraph n (k - 1))) =o[atTop]
    (fun n ↦ h (turanGraph n (k - 1)))

lemma GraphParameter.isStronglyESSWrt_def (h : GraphParameter) (k : ℕ) (P : GraphPartition) :
    h.IsStronglyESSWrt k P ↔
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (turanGraph n (k - 1))) ∧
      (fun n ↦ partitionTuranFun h n P - h (turanGraph n (k - 1))) =o[atTop]
        (fun n ↦ h (turanGraph n (k - 1))) := by rfl

/-- Every strongly `k`-ESS parameter is weakly `k`-ESS. -/
theorem GraphParameter.IsStronglyESS.isWeaklyESS {h : GraphParameter} {k : ℕ}
    (hESS : h.IsStronglyESS k) : h.IsWeaklyESS k :=
  fun _ _ F hF ↦ ⟨fun n ↦ turanGraph n (k - 1), hESS.1, hESS.2 F hF⟩

/-- Every weakly `k`-ESS property forces `2 ≤ k`. -/
theorem GraphParameter.IsWeaklyESS.two_le {h : GraphParameter} {k : ℕ}
    (hESS : h.IsWeaklyESS k) : 2 ≤ k := by
  by_contra! hk
  have hex : ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
    · exact ⟨Empty, inferInstance, ⊥, by simp⟩
    · exact ⟨Fin 1, inferInstance, ⊥, by simp [chromaticNumber_bot]⟩
  obtain ⟨W, _, F, hF⟩ := hex
  obtain ⟨T, hT, _⟩ := hESS F hF
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hT
  have h0 := hn₀ (max n₀ 1) (le_max_left _ _)
  rw [show k - 1 = 0 by omega] at h0
  have : Nonempty (Fin (max n₀ 1)) := ⟨⟨0, by omega⟩⟩
  exact not_isCompleteMultipartiteWithParts_zero_of_nonempty (T (max n₀ 1)) h0

/-- Every strongly `k`-ESS property forces `2 ≤ k`. -/
theorem GraphParameter.IsStronglyESS.two_le {h : GraphParameter} {k : ℕ}
    (hESS : h.IsStronglyESS k) : 2 ≤ k := hESS.isWeaklyESS.two_le

private lemma chromaticNumber_turanGraph_eq {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (turanGraph m k).chromaticNumber = (k : ℕ∞) := by
  have hnz : NeZero k := ⟨by omega⟩
  apply le_antisymm (Colorable.turanGraph m k).chromaticNumber_le
  have hhom : (⊤ : SimpleGraph (Fin k)) →g turanGraph m k :=
    ⟨Fin.castLEEmb hkm, fun {a b} hab ↦ by
      dsimp; simp only [turanGraph_adj, Fin.val_castLE,
        Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2]
      exact Fin.val_ne_of_ne hab⟩
  simpa using chromaticNumber_mono_of_hom hhom

private lemma exists_turanGraph_witness {P : GraphPartition} {k : ℕ}
    (hk2 : 2 ≤ k) (hSk : P.IsSuitableAt k) :
    ∃ m : ℕ, (turanGraph m k).chromaticNumber = (k : ℕ∞) ∧
      ∀ n (G : SimpleGraph (Fin n)), P.allowed G → (turanGraph m k).Free G := by
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hSk.2.2
  exact ⟨max m₁ k, chromaticNumber_turanGraph_eq (by omega) (le_max_right m₁ k),
    fun n G hG ↦ hm₁ (max m₁ k) (le_max_left m₁ k) G hG⟩

private lemma isLittleO_sub_of_bounds {P : GraphPartition} {h : GraphParameter} {m : ℕ}
    {F : SimpleGraph (Fin m)} {T : ∀ n, SimpleGraph (Fin n)} {g : ℕ → ℝ}
    (hallowed : ∀ᶠ n in atTop, P.allowed (T n))
    (hfree : ∀ n (G : SimpleGraph (Fin n)), P.allowed G → F.Free G)
    (hT_o : (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] g) :
    (fun n ↦ partitionTuranFun h n P - h (T n)) =o[atTop] g := by
  have hbound : ∀ᶠ n in atTop,
      ‖partitionTuranFun h n P - h (T n)‖ ≤ ‖turanTypeFun h n F - h (T n)‖ := by
    filter_upwards [hallowed] with n hn
    have hlow : h (T n) ≤ partitionTuranFun h n P := le_partitionTuranFun h hn
    have hupp : partitionTuranFun h n P ≤ turanTypeFun h n F := by
      rw [partitionTuranFun_def]
      refine csSup_le ⟨h (T n), T n, hn, rfl⟩ ?_
      rintro _ ⟨G, hGP, rfl⟩; exact le_turanTypeFun h (hfree n G hGP)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow),
      Real.norm_of_nonneg (sub_nonneg.mpr (hlow.trans hupp))]
    linarith
  exact (hbound.trans_isBigO (isBigO_refl _ _)).trans_isLittleO hT_o

/-- **General ESS transfer (strong case)**: if `h` is strongly `k`-ESS and `P` is a suitable
`GraphPartition` with abstract chromatic number `k`, then `h` is strongly `k`-ESS with respect to
`P`. -/
theorem GraphParameter.IsStronglyESS.wrt_of_isSuitable {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hESS : h.IsStronglyESS k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞)) : h.IsStronglyESSWrt k P := by
  have hk2 : 2 ≤ k := hESS.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  obtain ⟨m, hF_chi, hfree⟩ := exists_turanGraph_witness hk2 hSk
  have hall : ∀ᶠ n in atTop, P.allowed (turanGraph n (k - 1)) :=
    eventually_atTop.mpr ⟨(k - 1) * m₀, fun n hn ↦ hm₀ m₀ le_rfl (turanGraph n (k - 1))
      (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)⟩
  exact ⟨hESS.1, isLittleO_sub_of_bounds hall hfree (hESS.2 (turanGraph m k) hF_chi)⟩

private lemma two_le_degree_cycleGraph {m : ℕ} (v : Fin (m + 5)) :
    2 ≤ ((cycleGraph (m + 5)).neighborSet v).ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
  exact (cycleGraph_degree_three_le (n := m + 2) (v := v)).ge

private lemma cycleGraph_cliqueFree_three (m : ℕ) : (cycleGraph (m + 5)).CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff, isClique_iff] at ht
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) a₀
  obtain ⟨c, hc, hcb⟩ := Finset.exists_mem_ne
    (by rw [Finset.card_erase_of_mem ha₀]; omega : 1 < (t.erase a₀).card) b
  have hc' : c ∈ t := Finset.mem_of_mem_erase hc
  have hmem : ∀ x ∈ t, x ≠ a₀ → x = a₀ - 1 ∨ x = a₀ + 1 := fun x hx hxa ↦ by
    have hadj : x ∈ (cycleGraph (m + 5)).neighborFinset a₀ :=
      (mem_neighborFinset _ _ _).mpr (ht.1 ha₀ hx hxa.symm)
    rw [cycleGraph_neighborFinset (n := m + 3)] at hadj
    simpa [Finset.mem_insert, Finset.mem_singleton] using hadj
  have hadj : (cycleGraph (m + 5)).Adj (a₀ - 1) (a₀ + 1) := by
    rcases hmem b hb hba with rfl | rfl <;>
      rcases hmem c hc' (Finset.ne_of_mem_erase hc) with rfl | rfl
    · exact (hcb rfl).elim
    · exact ht.1 hb hc' hcb.symm
    · exact (ht.1 hb hc' hcb.symm).symm
    · exact (hcb rfl).elim
  rw [cycleGraph_adj] at hadj; simp_rw [sub_eq_iff_eq_add'] at hadj
  rcases hadj with h | h
  · have hv : (3 : Fin (m + 5)) = 1 + 1 + 1 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
        Nat.mod_eq_of_lt (by omega : 2 < m + 5), Nat.mod_eq_of_lt (by omega : 3 < m + 5)]
    have h3 : a₀ + (3 : Fin (m + 5)) = a₀ + 0 := by
      rw [hv]; calc a₀ + (1 + 1 + 1) = 1 + (a₀ + 1 + 1) := by abel
        _ = a₀ := h.symm
        _ = a₀ + 0 := by abel
    have h0 := congrArg Fin.val (add_left_cancel h3)
    simp [Nat.mod_eq_of_lt (by omega : 3 < m + 5)] at h0
  · have h1 : a₀ + (1 : Fin (m + 5)) = a₀ + 0 := by
      calc a₀ + 1 = a₀ - 1 + 1 := h
        _ = a₀ + 0 := by abel
    have h0 := congrArg Fin.val (add_left_cancel h1)
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 5)] at h0

private lemma not_isCompleteMultipartite_cycleGraph (m : ℕ) :
    ¬ (cycleGraph (m + 5)).IsCompleteMultipartite := by
  rw [not_isCompleteMultipartite_iff_exists_isPathGraph3Compl]
  refine ⟨0, 2, 3, ?_, ?_, ?_⟩
  · rw [cycleGraph_adj]; right; rw [sub_eq_iff_eq_add]; ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
      Nat.mod_eq_of_lt (by omega : 2 < m + 5), Nat.mod_eq_of_lt (by omega : 3 < m + 5)]
  · rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;>
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
        Nat.mod_eq_of_lt (by omega : 2 < m + 5), Nat.mod_eq_of_lt (by omega : 3 < m + 5)] at hv
  · rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;>
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
        Nat.mod_eq_of_lt (by omega : 3 < m + 5), Nat.mod_eq_of_lt (by omega : 4 < m + 5)] at hv

private lemma not_two_le_degree_star {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (e : G ≃g completeBipartiteGraph (Fin 1) (Fin k))
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) : False := by
  let w : Fin 1 ⊕ Fin k := Sum.inr ⟨0, hk⟩
  have hnc : (G.neighborSet (e.symm w)).ncard =
      ((completeBipartiteGraph (Fin 1) (Fin k)).neighborSet w).ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet, e.apply_symm_apply]
  have hnb : (completeBipartiteGraph (Fin 1) (Fin k)).neighborSet w = {Sum.inl 0} := by
    ext x; cases x with | inl a => simp [w, Fin.ext_iff] | inr b => simp [w]
  rw [hnb, Set.ncard_singleton] at hnc
  have := hdeg (e.symm w); omega

/-- **Theorem 1.1 counterexample (weak case)**: there exist a `GraphParameter` `h` and a suitable
`GraphPartition` `P` of abstract chromatic number `3` such that `h` is weakly `3`-ESS but not
weakly `3`-ESS with respect to `P`. -/
theorem exists_counterexample_weaklyESS_suitable :
    ∃ (h : GraphParameter) (P : GraphPartition),
      h.IsWeaklyESS 3 ∧ P.IsSuitable ∧ P.abstractChromaticNumber = 3 ∧
        ¬ h.IsWeaklyESSWrt 3 P := by
  classical
  let isStar {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (m - 1)))
  have isStar_congr : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {H : SimpleGraph W},
      G ≃g H → (isStar G ↔ isStar H) := fun _ _ _ _ e ↦
    ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.trans f⟩⟩⟩
  let h : GraphParameter :=
    { toFun := fun {V} _ G ↦ if isStar G then 2 * (Fintype.card V : ℝ)
        else if IsCompleteMultipartiteWithParts 2 G then 1 else (Fintype.card V : ℝ)
      congr_iso := fun {V W} _ _ G H e ↦ by
        simp only [isStar_congr e, Fintype.card_congr e.toEquiv,
          isCompleteMultipartiteWithParts_congr e] }
  let A : GraphClass := fun {V} G ↦ G.CliqueFree 3 ∧ ∀ v : V, 2 ≤ (G.neighborSet v).ncard
  have hA_iso : IsGraphClass A := fun V W G H e ⟨hcf, hdeg⟩ ↦
    ⟨hcf.comap e.symm.isContained, fun w ↦ by
      have hnc : (G.neighborSet (e.symm w)).ncard = (H.neighborSet w).ncard := by
        rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet, e.apply_symm_apply]
      exact hnc ▸ hdeg (e.symm w)⟩
  let P := GraphPartition.ofAllowed A hA_iso
  have hWeak : h.IsWeaklyESS 3 := by
    intro W _ F hF
    have hnot2 : ¬ F.Colorable 2 := by rw [← chromaticNumber_le_iff_colorable, hF]; exact by decide
    let T : ∀ n, SimpleGraph (Fin n) := fun n ↦ if hn : 1 ≤ n then
      (completeBipartiteGraph (Fin 1) (Fin (n - 1))).comap
        (finSumFinEquiv.trans (finCongr (by omega : 1 + (n - 1) = n))).symm else ⊥
    have hT_iso : ∀ {n : ℕ}, 1 ≤ n →
        Nonempty (T n ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) := fun {n} hn ↦ by
      simp only [T, hn, ↓reduceDIte]; exact ⟨Iso.comap _ _⟩
    have hT_parts : ∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (3 - 1) (T n) :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        obtain ⟨e⟩ := hT_iso hn
        rw [isCompleteMultipartiteWithParts_congr e, isCompleteMultipartiteWithParts_iff]
        exact ⟨IsCompleteMultipartite.completeBipartiteGraph _ _,
          (CompleteBipartiteGraph.bicoloring _ _).colorable⟩⟩
    have hT_free : ∀ {n : ℕ}, 1 ≤ n → F.Free (T n) := fun {n} hn ↦ by
      obtain ⟨e⟩ := hT_iso hn; rw [free_congr .refl e]
      exact free_of_colorable hnot2 (CompleteBipartiteGraph.bicoloring _ _).colorable
    have hT_eq : ∀ᶠ n in atTop, turanTypeFun h n F - h (T n) = 0 := by
      refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      have histar : isStar (T n) := ⟨n, hn, hT_iso (by omega)⟩
      have hTn_val : h (T n) = 2 * (n : ℝ) := by
        change (if isStar (T n) then _ else _) = _; simp [histar]
      have hlow : h (T n) ≤ turanTypeFun h n F := le_turanTypeFun h (hT_free (by omega))
      have hupp : turanTypeFun h n F ≤ h (T n) := by
        rw [turanTypeFun_def]; refine csSup_le ⟨h (T n), T n, hT_free (by omega), rfl⟩ ?_
        rintro _ ⟨G, _, rfl⟩; rw [hTn_val]
        change (if isStar G then _ else if IsCompleteMultipartiteWithParts 2 G then _ else _) ≤ _
        split_ifs <;> try simp only [Fintype.card_fin]
        all_goals linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      linarith
    exact ⟨T, hT_parts, (isLittleO_zero _ _).congr' (hT_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩
  have hSuitAt : P.IsSuitableAt 3 := by
    refine ⟨by omega, eventually_atTop.mpr ⟨2, fun n hn W _ G hG ↦ ?_⟩,
      eventually_atTop.mpr ⟨3, fun n hn W _ G hG ⟨f⟩ ↦ ?_⟩⟩
    · obtain ⟨V, _, hcard, ⟨e⟩⟩ := hG
      refine ⟨(cliqueFree_completeMultipartiteGraph V (by simp)).comap e.isContained, fun w ↦ ?_⟩
      rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet]
      rcases e w with ⟨i, vi⟩; let j : Fin 2 := if i = 0 then 1 else 0
      have hij : i ≠ j := by fin_cases i <;> simp [j]
      have hsub : (fun x : V j ↦ (⟨j, x⟩ : Σ k, V k)) '' Set.univ ⊆
          (completeMultipartiteGraph V).neighborSet ⟨i, vi⟩ := by
        rintro _ ⟨x, -, rfl⟩; simp [hij]
      have himg : ((fun x : V j ↦ (⟨j, x⟩ : Σ k, V k)) '' Set.univ).ncard =
          Fintype.card (V j) := by
        rw [Set.ncard_image_of_injective _ (fun _ _ hxy ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hxy; exact hxy),
          Set.ncard_univ, Nat.card_eq_fintype_card]
      exact (hn.trans (hcard j)).trans (himg ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    · rw [GraphPartition.ofAllowed_allowed] at hG
      exact (not_cliqueFree_iff_top_isContained 3).mpr
        ((top_isIndContained_turanGraph hn).isContained.trans ⟨f⟩) hG.1
  refine ⟨h, P, hWeak, Or.inr ⟨3, hSuitAt⟩, hSuitAt.abstractChromaticNumber_eq,
    fun ⟨T, hTp, hTo⟩ ↦ ?_⟩
  have hP_val : ∀ᶠ n in atTop, partitionTuranFun h n P = (n : ℝ) := by
    refine eventually_atTop.mpr ⟨5, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hcyc_all : P.allowed (cycleGraph (m + 5)) :=
      ⟨cycleGraph_cliqueFree_three m, two_le_degree_cycleGraph⟩
    have hcyc_nc : ¬ IsCompleteMultipartiteWithParts 2 (cycleGraph (m + 5)) := by
      rw [isCompleteMultipartiteWithParts_iff]
      exact fun ⟨hcm, _⟩ ↦ not_isCompleteMultipartite_cycleGraph m hcm
    have hcyc_ns : ¬ isStar (cycleGraph (m + 5)) := fun ⟨k, hk, ⟨e⟩⟩ ↦
      not_two_le_degree_star (by omega) e two_le_degree_cycleGraph
    have hcyc_val : h (cycleGraph (m + 5)) = ((m + 5 : ℕ) : ℝ) := by
      change (if isStar _ then _ else if IsCompleteMultipartiteWithParts 2 _ then _ else _) = _
      rw [ite_eq_right_iff.mpr fun hc ↦ (hcyc_ns hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hcyc_nc hc).elim]; simp
    refine le_antisymm ?_ (hcyc_val ▸ le_partitionTuranFun h hcyc_all)
    rw [partitionTuranFun_def]
    refine csSup_le ⟨h (cycleGraph (m + 5)), cycleGraph (m + 5), hcyc_all, rfl⟩ ?_
    rintro _ ⟨G, hGP, rfl⟩
    have hG_ns : ¬ isStar G := fun ⟨k, hk, ⟨e⟩⟩ ↦ not_two_le_degree_star (by omega) e hGP.2
    change (if isStar G then _ else if IsCompleteMultipartiteWithParts 2 G then _ else _) ≤ _
    rw [ite_eq_right_iff.mpr fun hc ↦ (hG_ns hc).elim]
    split_ifs
    · exact_mod_cast (by omega : 1 ≤ m + 5)
    · simp only [Fintype.card_fin]; exact le_rfl
  obtain ⟨n, hn5, hn_part, hn_val, hn_b⟩ := ((eventually_ge_atTop 5).and
    (hTp.and (hP_val.and (hTo.bound (by norm_num : (0 : ℝ) < 1 / 4))))).exists
  rw [hn_val] at hn_b
  have hn_r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  by_cases hstar : isStar (T n)
  · have hTn : h (T n) = 2 * (n : ℝ) := by
      change (if isStar (T n) then _ else _) = _; simp [hstar]
    rw [hTn] at hn_b
    have h1 : (n : ℝ) ≤ ‖(n : ℝ) - 2 * (n : ℝ)‖ := by
      rw [show (n : ℝ) - 2 * (n : ℝ) = -(n : ℝ) by ring, norm_neg,
        Real.norm_of_nonneg (by positivity)]
    have h2 : (1 / 4 : ℝ) * ‖2 * (n : ℝ)‖ = (n : ℝ) / 2 := by
      rw [Real.norm_of_nonneg (by positivity)]; ring
    linarith
  · have hTn : h (T n) = 1 := by
      change (if isStar (T n) then _
        else if IsCompleteMultipartiteWithParts 2 (T n) then _ else _) = _
      simp [hstar, hn_part]
    rw [hTn] at hn_b
    have h1 : (n : ℝ) - 1 ≤ ‖(n : ℝ) - 1‖ := le_abs_self _
    have h2 : (1 / 4 : ℝ) * ‖(1 : ℝ)‖ = 1 / 4 := by norm_num
    linarith

/-- **Repaired weak `k`-ESS transfer (hereditary case)**: if `h` is weakly `k`-ESS and `P` is a
hereditary suitable `GraphPartition` with abstract chromatic number `k`, then `h` is weakly `k`-ESS
with respect to `P`. -/
theorem GraphParameter.IsWeaklyESS.wrt_of_isHereditary {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hESS : h.IsWeaklyESS k) (hHer : P.IsHereditary)
    (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞)) :
    h.IsWeaklyESSWrt k P := by
  have hk2 : 2 ≤ k := hESS.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m, hF_chi, hfree⟩ := exists_turanGraph_witness hk2 hSk
  obtain ⟨T, hT_parts, hT_o⟩ := hESS (turanGraph m k) hF_chi
  have hall : ∀ᶠ n in atTop, P.allowed (T n) :=
    hT_parts.mono fun _ hTn ↦ hHer.allowed_completeMultipartite_of_isSuitableAt hSk hTn
  exact ⟨T, hT_parts, isLittleO_sub_of_bounds hall hfree hT_o⟩

/-- **Repaired weak `k`-ESS transfer (large-part witness case)**: if `h` is weakly `k`-ESS and
every weak-ESS witness sequence `T` admits an asymptotically equivalent sequence `T'` of complete
`(k - 1)`-partite graphs whose minimum part sizes tend to infinity, then `h` is weakly `k`-ESS
with respect to any suitable partition `P` of abstract chromatic number `k`. -/
theorem GraphParameter.IsWeaklyESS.wrt_of_isSuitable_of_minPart {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hESS : h.IsWeaklyESS k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    (hMin : ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
      ∀ T : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) →
        (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n)) →
        ∃ T' : ∀ n, SimpleGraph (Fin n),
          (∀ m : ℕ, ∀ᶠ n in atTop, IsCompleteMultipartiteWithMinPart (k - 1) m (T' n)) ∧
          (fun n ↦ h (T n) - h (T' n)) =o[atTop] (fun n ↦ h (T' n))) :
    h.IsWeaklyESSWrt k P := by
  have hk2 : 2 ≤ k := hESS.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  obtain ⟨m, hF_chi, hfree⟩ := exists_turanGraph_witness hk2 hSk
  obtain ⟨T, hT_parts, hT_o⟩ := hESS (turanGraph m k) hF_chi
  obtain ⟨T', hT'_min, hTT'_o⟩ := hMin (turanGraph m k) hF_chi T hT_parts hT_o
  have hT_bigO : (fun n ↦ h (T n)) =O[atTop] (fun n ↦ h (T' n)) := by
    simpa [sub_add_cancel] using hTT'_o.isBigO.add (isBigO_refl (fun n ↦ h (T' n)) atTop)
  have hF_o : (fun n ↦ turanTypeFun h n (turanGraph m k) - h (T' n)) =o[atTop]
      (fun n ↦ h (T' n)) := by
    simpa [sub_add_sub_cancel] using (hT_o.trans_isBigO hT_bigO).add hTT'_o
  exact ⟨T', (hT'_min 0).mono fun _ h ↦ h.isCompleteMultipartiteWithParts,
    isLittleO_sub_of_bounds ((hT'_min m₀).mono fun _ hm ↦ hm₀ m₀ le_rfl _ hm) hfree hF_o⟩

/-- The edge-count graph parameter `h(G) = #G.edgeFinset`. -/
@[expose]
noncomputable def edgeCountParameter : GraphParameter where
  toFun {_} _ G := by classical exact (G.edgeFinset.card : ℝ)
  congr_iso {_ _} _ _ _ _ e := by classical exact_mod_cast e.card_edgeFinset_eq

@[simp] lemma edgeCountParameter_apply {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeCountParameter G = (G.edgeFinset.card : ℝ) := by
  classical
  dsimp [edgeCountParameter]
  congr 1; convert rfl

/-- Counting edges fails to be weakly `2`-ESS (witnessed by `P_3`). -/
theorem not_isWeaklyESS_edgeCountParameter_two : ¬ edgeCountParameter.IsWeaklyESS 2 := by
  intro hESS
  have hchi : (pathGraph 3).chromaticNumber = (2 : ℕ∞) := by
    simpa using chromaticNumber_pathGraph 3 (by decide)
  obtain ⟨T, hT_parts, hT_o⟩ := hESS (pathGraph 3) hchi
  have hT_zero : ∀ᶠ n in atTop, edgeCountParameter (T n) = 0 := by
    refine hT_parts.mono fun n hTn ↦ ?_
    obtain ⟨V, _, ⟨e⟩⟩ := hTn
    have : Subsingleton (Fin (2 - 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hTbot : T n = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      intro huv
      exact (e.map_rel_iff.mpr huv) (Subsingleton.elim (e u).1 (e v).1)
    rw [hTbot]; simp [edgeCountParameter_apply]
  have hzero : ∀ᶠ n in atTop, turanTypeFun edgeCountParameter n (pathGraph 3) = 0 := by
    filter_upwards [hT_o.bound one_pos, hT_zero] with n hn1 hn2; simpa [hn2] using hn1
  obtain ⟨n, hn2, hn0⟩ := ((eventually_ge_atTop 2).and hzero).exists
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(⟨0, by omega⟩, ⟨1, by omega⟩)}
  have hG_deg : ∀ v : Fin n, G.degree v ≤ 1 := fun v ↦ by
    classical
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ if v = ⟨0, by omega⟩ then {⟨1, by omega⟩}
        else if v = ⟨1, by omega⟩ then {⟨0, by omega⟩} else ∅ := by
      intro w hw; rw [mem_neighborFinset] at hw
      simp only [G, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hw
      rcases hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        simp [hne]
    exact (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
  have hG_free : (pathGraph 3).Free G := by
    classical
    intro ⟨f⟩
    have hmax := f.maxDegree_mono
    have hdeg1 : G.maxDegree ≤ 1 := G.maxDegree_le_of_forall_degree_le 1 hG_deg
    have hP3 : 2 ≤ (pathGraph 3).maxDegree :=
      (by decide : (pathGraph 3).degree 1 = 2) ▸ degree_le_maxDegree (pathGraph 3) 1
    omega
  have hG_edge : 1 ≤ edgeCountParameter G := by
    classical
    rw [edgeCountParameter_apply, ← Nat.cast_one, Nat.cast_le]
    have hmem : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈ G.edgeFinset := by
      rw [mem_edgeFinset]; exact ⟨Set.mem_singleton _, by simp [Fin.ext_iff]⟩
    convert Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)
  have hle : 1 ≤ turanTypeFun edgeCountParameter n (pathGraph 3) :=
    hG_edge.trans (le_turanTypeFun edgeCountParameter hG_free)
  rw [hn0] at hle; linarith

/-- Counting edges fails to be strongly `2`-ESS. -/
theorem not_isStronglyESS_edgeCountParameter_two : ¬ edgeCountParameter.IsStronglyESS 2 :=
  fun h ↦ not_isWeaklyESS_edgeCountParameter_two h.isWeaklyESS

/-- **Intended-domain benchmark**: for every `k ≥ 3`, counting edges (`edgeCountParameter`) is
strongly `k`-ESS under standard Lean axioms via `SimpleGraph.erdos_stone_turanGraph`. -/
theorem isStronglyESS_edgeCountParameter {k : ℕ} (hk : 3 ≤ k) :
    edgeCountParameter.IsStronglyESS k := by
  classical
  refine ⟨eventually_atTop.mpr ⟨0, fun n _ ↦
    isCompleteMultipartiteWithParts_turanGraph n (by omega)⟩, fun {W} _ F hF ↦ ?_⟩
  have hF_col : F.Colorable k := chromaticNumber_le_iff_colorable.mp hF.le
  have hF_not_col : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hF]
    intro hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  have hF_ne_bot : F ≠ ⊥ := fun hbot ↦ hF_not_col (by
    rw [hbot]; exact (Colorable.mono (by omega : 1 ≤ k - 1) (by simp)))
  have hF_sub : F ⊑ turanGraph (k * Fintype.card W) k := by
    have h1 : F ⊑ completeEquipartiteGraph k (Fintype.card W) :=
      isContained_completeEquipartiteGraph_of_colorable hF_col.some (Fintype.card W)
        fun c ↦ Fintype.card_le_of_injective _ Subtype.val_injective
    exact h1.trans ⟨completeEquipartiteGraph.turanGraph.toCopy⟩
  have hlow : ∀ n : ℕ,
      edgeCountParameter (turanGraph n (k - 1)) ≤ turanTypeFun edgeCountParameter n F := fun n ↦ by
    have hnz : NeZero (k - 1) := ⟨by omega⟩
    exact le_turanTypeFun edgeCountParameter
      (free_of_colorable hF_not_col (Colorable.turanGraph n (k - 1)))
  rw [isLittleO_iff]; intro c hc
  obtain ⟨n₀, hn₀⟩ := erdos_stone_turanGraph (p := k) (by omega) (Fintype.card W)
    (show 0 < c / 8 by positivity)
  refine eventually_atTop.mpr ⟨max n₀ (k - 1), fun n hn ↦ ?_⟩
  have hn_n₀ : n₀ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_left _ _).trans hn
  have hupp_turan : turanTypeFun edgeCountParameter n F ≤
      edgeCountParameter (turanGraph n (k - 1)) + (c / 8) * (n : ℝ) ^ 2 := by
    rw [turanTypeFun_def]
    refine csSup_le ⟨edgeCountParameter ⊥, ⊥, free_bot hF_ne_bot, rfl⟩ ?_
    rintro _ ⟨G, hG_free, rfl⟩; by_contra! hgt
    refine hG_free (hF_sub.trans (hn₀ G hn_n₀ ?_))
    rw [Fintype.card_fin]; simpa [edgeCountParameter_apply] using hgt.le
  have hturan_low : (n : ℝ) ^ 2 / 8 ≤ edgeCountParameter (turanGraph n (k - 1)) := by
    have hsub := sub_le_card_edgeFinset_turanGraph_real n (k - 1) (by omega)
    have hdiv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k - 1))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hrn : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    have hrn2 : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [edgeCountParameter_apply]; nlinarith
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hlow n)),
    Real.norm_of_nonneg (by rw [edgeCountParameter_apply]; exact Nat.cast_nonneg _)]
  nlinarith

end TuranTypeAndESS

end Papers.arxiv_2410_09617
