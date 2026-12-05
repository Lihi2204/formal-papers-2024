module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Polynomials counting group
   colorings in graphs", arXiv:2409.12404, https://arxiv.org/abs/2409.12404, DOI:
   https://doi.org/10.1016/j.ejc.2026.104348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.AssigningPolynomialOrder
public import Papers.arxiv_2409_12404.DeletionContraction

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# Tensions, Graphic Regular Chain Groups, and Dual-Order-Compatible Expansions

Section 3 (`\label{Sec3-0}`, `Manuscript.tex:488--715`) of `arXiv:2409.12404` (Houshan Fu) under
standard Lean axioms.

## Main declarations

* Coboundary & tensions: `edgeExt`, `coboundary`, `coboundaryHom`, `IsTension`, `tensionSubgroup`,
  `IsFTension`, `fTensionSet`, `fTensionCount`.
* Graphic chain groups & duality: `graphicIncidenceMatrix`,
  `graphicIncidenceMatrix_isTotallyUnimodular`, `graphicChainGroup`, `graphicBondChainGroup`,
  `isRegularChainGroup_graphicChainGroup`, `chainGroupOrtho_graphicChainGroup_eq`,
  `cycleChainExt`, `isPrimitiveChain_cycleChainExt`,
  `chainGroupMatroid_graphicChainGroup_eq_cycleMatroid`,
  `closure_cycleChainExt_eq_graphicChainGroup`, `mem_tensionSubgroup_iff_forall_cycleChain`,
  `tensionSubgroup_iff_mem_groupChainSubgroup`.
* Kochol (2024) bridges & Corollary 3.2: `cycleMatroidAssigning`, `graphCompatDelta`,
  `graphCompatDelta_eq_compatIndicator`, `inducedChainHom`,
  `inducedAssigning_eq_homCircuitAssigning`, `IsHomogeneousAssigning.of_isAdmissible`,
  `kochol_assigningPoly_thm1_eval`, `kochol_assigningPoly_thm1`, `properTensionDiffSet`,
  `fTensionEquiv`, `mem_properHomChainSet_graphicChainGroup_iff`,
  `properHomChainSet_graphicChainGroup_equiv`,
  `groupColoringCount_eq_card_pow_mul_fTensionCount`, `tensionAssigningPoly_eq_assigningPoly`,
  `assigningPoly_eval_eq_fTensionCount`, `tensionAssigningPoly_eval_eq_fTensionCount`,
  `natDegree_tensionAssigningPoly_eq_graphRank`,
  `tensionAssigningPoly_eq_zero_of_isLoopAt_eq_zero`,
  `tensionAssigningPoly_of_edgeSet_eq_empty`, `tensionAssigningPoly_of_isBridge`,
  `tensionAssigningPoly_of_isLoopAt`, `tensionAssigningPoly_eq_delete_sub_contract`.
* Dual-order expansion (Theorem 3.5 & Corollary 3.6): `kochol_assigningPoly_linearOrdering_thm2`,
  `dualOrderCompatibleSubsets`,
  `mem_dualOrderCompatibleSubsets_iff_isDualOrderCompatible`,
  `tensionAssigningPoly_eq_sum_dualOrderCompatible`,
  `cycleAssigningPoly_eq_sum_dualOrderCompatible`,
  `exists_counterexample_otherExpression_cycleAssigningPoly`.

## Source correspondence

`Manuscript.tex` (`arXiv:2409.12404`, lines 488--715):

* Regular chain groups and primitive chains (lines 492--516, 551--570):
  `graphicIncidenceMatrix`, `graphicChainGroup`, `graphicBondChainGroup`,
  `chainGroupOrtho_graphicChainGroup_eq`, `chainGroupMatroid_graphicChainGroup_eq_cycleMatroid`,
  `tensionSubgroup_iff_mem_groupChainSubgroup`.
* Theorem 3.1 (Kochol 2024, Theorem 1, lines 539--549): `kochol_assigningPoly_thm1_eval`,
  `kochol_assigningPoly_thm1`.
* Corollary 3.2 (Assigning polynomial for `(A, f)`-tensions, lines 571--586):
  `groupColoringCount_eq_card_pow_mul_fTensionCount`, `tensionAssigningPoly_eq_assigningPoly`,
  `tensionAssigningPoly_eval_eq_fTensionCount`, `natDegree_tensionAssigningPoly_eq_graphRank`,
  `tensionAssigningPoly_eq_zero_of_isLoopAt_eq_zero`,
  `tensionAssigningPoly_of_edgeSet_eq_empty`, `tensionAssigningPoly_of_isBridge`,
  `tensionAssigningPoly_of_isLoopAt`, `tensionAssigningPoly_eq_delete_sub_contract`.
* Lemma 3.3 (Bijection between `Δ_f(G, A)` and `A_f[G]`, lines 591--602):
  `properTensionDiffSet`, `fTensionEquiv`.
* Lemma 3.4 (Identification `A_ψ[Γ(G)] = A_f[G]`, lines 604--618):
  `mem_properHomChainSet_graphicChainGroup_iff`, `properHomChainSet_graphicChainGroup_equiv`.
* Theorem 3.5 (Kochol 2024, Theorem 2, lines 658--663):
  `kochol_assigningPoly_linearOrdering_thm2`.
* Corollary 3.6 (Dual-order-compatible expansions, lines 693--715): `dualOrderCompatibleSubsets`,
  `mem_dualOrderCompatibleSubsets_iff_isDualOrderCompatible`,
  `tensionAssigningPoly_eq_sum_dualOrderCompatible`,
  `cycleAssigningPoly_eq_sum_dualOrderCompatible` (repaired second formula including the
  `k^{c(G)}` factor and `-c(G)` exponent shift; see `README.md#formalization-notes`), and
  `exists_counterexample_otherExpression_cycleAssigningPoly`.
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v

variable {V : Type u} {E : Type v}

/-! ### 1. Coboundary, Tensions, and Graphic Regular Chain Groups -/

private lemma fin2_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  have ha := a.2; have hb := b.2; simp only [Fin.ext_iff, Fin.val_zero] at h ⊢; omega

private lemma finsum_edgeSet_eq_finsum {A : Type*} [AddCommMonoid A] {G : Graph V E}
    {f : E → A} (hf : Function.support f ⊆ E(G)) : (∑ᶠ e : E(G), f e.1) = ∑ᶠ e : E, f e := by
  rw [finsum_set_coe_eq_finsum_mem]; exact (finsum_mem_inter_support_eq' f E(G) univ
    fun _ hx ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ hf hx⟩).trans (finsum_mem_univ f)

private lemma hasFiniteSupport_smul_left {ι A : Type*} [AddCommGroup A] {f : ι → ℤ}
    (hf : f.HasFiniteSupport) (g : ι → A) : (fun i ↦ f i • g i).HasFiniteSupport :=
  hf.subset fun _ hi h0 ↦ hi (by simp [h0])

/-- Extend `t : E(G) → A` by `0` outside `E(G)`. -/
noncomputable def edgeExt (G : Graph V E) {A : Type*} [Zero A] (t : E(G) → A) : E → A := by
  classical exact fun e ↦ if he : e ∈ E(G) then t ⟨e, he⟩ else 0
lemma edgeExt_def (G : Graph V E) {A : Type*} [Zero A] (t : E(G) → A) : edgeExt G t =
    fun e ↦ by classical exact if he : e ∈ E(G) then t ⟨e, he⟩ else 0 := by rfl
@[simp, grind =] lemma edgeExt_apply_mem (G : Graph V E) {A : Type*} [Zero A] (t : E(G) → A)
    (e : E(G)) : edgeExt G t e.1 = t e := by classical simp [edgeExt, e.2]
@[simp, grind =] lemma edgeExt_apply_notMem (G : Graph V E) {A : Type*} [Zero A] (t : E(G) → A)
    {e : E} (he : e ∉ E(G)) : edgeExt G t e = 0 := by classical simp [edgeExt, he]

/-- Coboundary $\delta c : E(G) \to A$ of `c : V(G) → A`. -/
noncomputable def coboundary {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (c : V(G) → A) : E(G) → A := fun e ↦ ∑ᶠ v : V(G), incidenceEntry G D v e • c v
lemma coboundary_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (c : V(G) → A) :
    coboundary G D c = fun e ↦ ∑ᶠ v : V(G), incidenceEntry G D v e • c v := by rfl
@[simp, grind =] lemma coboundary_apply {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (c : V(G) → A) (e : E(G)) :
    coboundary G D c e = c (D.head e) - c (D.tail e) := finsum_incidenceEntry_smul G D c e

/-- Additive group homomorphism `c ↦ coboundary G D c`. -/
noncomputable def coboundaryHom (A : Type*) [AddCommGroup A] (G : Graph V E) (D : G.Orientation) :
    (V(G) → A) →+ (E(G) → A) where
  toFun := coboundary G D; map_zero' := _root_.funext fun _ ↦ by simp
  map_add' _ _ := _root_.funext fun _ ↦ by simp [sub_add_sub_comm]
@[simp, grind =] lemma coboundaryHom_apply {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (c : V(G) → A) : coboundaryHom A G D c = coboundary G D c := by rfl

/-- An `A`-tension of `G` under `D` is any map in the image of `coboundary G D`. -/
def IsTension {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation) (t : E(G) → A) :
    Prop := ∃ c : V(G) → A, t = coboundary G D c
@[simp, grind =] lemma isTension_iff {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (t : E(G) → A) : IsTension G D t ↔ ∃ c, t = coboundary G D c := by rfl

/-- The additive subgroup $\Delta(G, A)$ of `A`-tensions of `G` under `D`. -/
noncomputable def tensionSubgroup (G : Graph V E) (D : G.Orientation) (A : Type*)
    [AddCommGroup A] : AddSubgroup (E(G) → A) := (coboundaryHom A G D).range
lemma tensionSubgroup_def (G : Graph V E) (D : G.Orientation) (A : Type*) [AddCommGroup A] :
    tensionSubgroup G D A = (coboundaryHom A G D).range := by rfl
lemma mem_tensionSubgroup_iff {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (t : E(G) → A) : t ∈ tensionSubgroup G D A ↔ IsTension G D t := by
  simp only [tensionSubgroup, AddMonoidHom.mem_range, coboundaryHom_apply, isTension_iff, eq_comm]

/-- `t : E(G) → A` is an `(A, f)`-tension if it is a tension avoiding `f e` at every `e`. -/
def IsFTension {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation) (f t : E(G) → A) :
    Prop := IsTension G D t ∧ ∀ e : E(G), t e ≠ f e
lemma isFTension_iff {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f t : E(G) → A) : IsFTension G D f t ↔ IsTension G D t ∧ ∀ e : E(G), t e ≠ f e := by rfl

/-- The set $\Delta_f(G, A)$ of all `(A, f)`-tensions of `G` under `D`. -/
def fTensionSet {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation) (f : E(G) → A) :
    Set (E(G) → A) := {t : E(G) → A | IsFTension G D f t}
lemma fTensionSet_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) : fTensionSet G D f = {t : E(G) → A | IsFTension G D f t} := by rfl
lemma mem_fTensionSet_iff {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f t : E(G) → A) : t ∈ fTensionSet G D f ↔ IsFTension G D f t := by rfl

/-- Number $|\Delta_f(G, A)|$ of `(A, f)`-tensions of `G` under `D`. -/
noncomputable def fTensionCount {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) : ℕ := (fTensionSet G D f).ncard
lemma fTensionCount_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) : fTensionCount G D f = (fTensionSet G D f).ncard := by rfl

/-- Signed incidence matrix `M_{D(G)} : Matrix V(G) E ℤ`. -/
noncomputable def graphicIncidenceMatrix (G : Graph V E) (D : G.Orientation) :
    Matrix V(G) E ℤ := by
  classical exact Matrix.of fun v e ↦ if he : e ∈ E(G) then incidenceEntry G D v ⟨e, he⟩ else 0
@[simp] lemma graphicIncidenceMatrix_apply (G : Graph V E) (D : G.Orientation) (v : V(G))
    (e : E(G)) : graphicIncidenceMatrix G D v e.1 = incidenceEntry G D v e := by
  classical simp [graphicIncidenceMatrix, e.2]
lemma graphicIncidenceMatrix_apply_mem (G : Graph V E) (D : G.Orientation) (v : V(G))
    {e : E} (he : e ∈ E(G)) : graphicIncidenceMatrix G D v e = incidenceEntry G D v ⟨e, he⟩ := by
  classical simp [graphicIncidenceMatrix, he]
@[simp] lemma graphicIncidenceMatrix_apply_of_notMem (G : Graph V E) (D : G.Orientation)
    (v : V(G)) {e : E} (he : e ∉ E(G)) : graphicIncidenceMatrix G D v e = 0 := by
  classical simp [graphicIncidenceMatrix, he]

/-- `graphicIncidenceMatrix G D` is totally unimodular. -/
theorem graphicIncidenceMatrix_isTotallyUnimodular (G : Graph V E) (D : G.Orientation) :
    (graphicIncidenceMatrix G D).IsTotallyUnimodular := by
  classical
  refine Matrix.isTotallyUnimodular_of_col_signed (fun v e ↦ ?_)
    (fun e _ _ h1 h2 ↦ ?_) (fun e _ _ h1 h2 ↦ ?_)
  · by_cases he : e ∈ E(G)
    · rw [graphicIncidenceMatrix_apply_mem G D v he, incidenceEntry_eq_cases]
      split_ifs <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨-1, rfl⟩; exact ⟨0, rfl⟩]
    · rw [graphicIncidenceMatrix_apply_of_notMem G D v he]; exact ⟨0, rfl⟩
  all_goals
    by_cases he : e ∈ E(G) <;> [simp only [graphicIncidenceMatrix_apply_mem G D _ he,
      incidenceEntry_eq_cases] at h1 h2; simp [he] at h1]
    split_ifs at h1 h2 <;> simp_all

/-- Regular chain group $\Gamma(G)$ on `E(G)` associated with `graphicIncidenceMatrix G D`. -/
noncomputable def graphicChainGroup (G : Graph V E) (D : G.Orientation) : AddSubgroup (E → ℤ) :=
  (graphicIncidenceMatrix G D).chainGroup E(G)
lemma graphicChainGroup_def (G : Graph V E) (D : G.Orientation) :
    graphicChainGroup G D = (graphicIncidenceMatrix G D).chainGroup E(G) := by rfl

/-- Graphic bond chain group $\Delta(G)$ generated by rows of `graphicIncidenceMatrix G D`. -/
noncomputable def graphicBondChainGroup (G : Graph V E) (D : G.Orientation) :
    AddSubgroup (E → ℤ) := (graphicIncidenceMatrix G D).rowSpanChainGroup E(G)
lemma graphicBondChainGroup_def (G : Graph V E) (D : G.Orientation) :
    graphicBondChainGroup G D = (graphicIncidenceMatrix G D).rowSpanChainGroup E(G) := by rfl

/-- `graphicChainGroup G D` is a regular chain group on `E(G)`. -/
theorem isRegularChainGroup_graphicChainGroup (G : Graph V E) [Finite V(G)] (D : G.Orientation) :
    IsRegularChainGroup E(G) (graphicChainGroup G D) :=
  isRegularChainGroup_of_isTotallyUnimodular (graphicIncidenceMatrix_isTotallyUnimodular G D) E(G)

/-- Orthogonal duality $\Delta(G) = \Gamma(G)^\perp$ on any edge-finite multigraph `G`. -/
theorem chainGroupOrtho_graphicChainGroup_eq (G : Graph V E) [Finite E(G)] (D : G.Orientation) :
    chainGroupOrtho E(G) (graphicChainGroup G D) = graphicBondChainGroup G D := by
  rw [graphicChainGroup_def, graphicBondChainGroup_def, ← orthoChainGroup_eq_chainGroupOrtho]
  exact (graphicIncidenceMatrix_isTotallyUnimodular G D).orthoChainGroup_eq_rowSpanChainGroup
    (Set.toFinite E(G))

/-- Extension of `cycleChain G D C : E(G) → ℤ` by `0` outside `E(G)`. -/
noncomputable def cycleChainExt (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    E → ℤ := edgeExt G (cycleChain G D C)
lemma cycleChainExt_def (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    cycleChainExt G D C = edgeExt G (cycleChain G D C) := by rfl
@[simp] lemma cycleChainExt_apply_mem (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G)
    (e : E(G)) : cycleChainExt G D C e.1 = cycleChain G D C e := edgeExt_apply_mem _ _ _
@[simp] lemma cycleChainExt_apply_notMem (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G)
    {e : E} (he : e ∉ E(G)) : cycleChainExt G D C e = 0 := edgeExt_apply_notMem _ _ he
@[simp] theorem support_cycleChainExt (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    Function.support (cycleChainExt G D C) = E(C.1) := by
  ext e; by_cases he : e ∈ E(G)
  · simp [cycleChainExt_apply_mem G D C ⟨e, he⟩, cycleChain_ne_zero_iff]
  · exact ⟨fun h0 ↦ absurd (cycleChainExt_apply_notMem G D C he) h0,
      fun hC ↦ absurd (C.2.le.edgeSet_mono hC) he⟩

private lemma finsum_cycleChainExt_smul {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (C : CycleSubgraph G) (g : E → A) :
    (∑ᶠ e : E, cycleChainExt G D C e • g e) = ∑ᶠ e : E(G), cycleChain G D C e • g e.1 := by
  simpa [cycleChainExt_apply_mem] using (finsum_edgeSet_eq_finsum (f := fun e ↦
    cycleChainExt G D C e • g e) fun _ he ↦ C.2.le.edgeSet_mono <|
      support_cycleChainExt G D C ▸ fun h0 ↦ Function.mem_support.mp he (by simp [h0])).symm

private lemma ker_incidenceEntry_of_mem_graphicChainGroup {G : Graph V E} {D : G.Orientation}
    {g : E → ℤ} (hg : g ∈ graphicChainGroup G D) (v : V(G)) :
    (∑ᶠ e : E(G), incidenceEntry G D v e * g e.1) = 0 := by
  have hg' := (Matrix.mem_chainGroup_iff _ _ _).mp (graphicChainGroup_def G D ▸ hg)
  simpa [graphicIncidenceMatrix_apply] using (finsum_edgeSet_eq_finsum
    (f := fun e ↦ graphicIncidenceMatrix G D v e * g e) fun _ he ↦
      hg'.1 (mul_ne_zero_iff.mp (Function.mem_support.mp he)).2).trans (hg'.2.2 v)

/-- For every cycle subgraph `C`, `cycleChainExt G D C ∈ graphicChainGroup G D`. -/
theorem cycleChainExt_mem_graphicChainGroup (G : Graph V E) (D : G.Orientation)
    (C : CycleSubgraph G) : cycleChainExt G D C ∈ graphicChainGroup G D := by
  rw [graphicChainGroup_def, Matrix.mem_chainGroup_iff, support_cycleChainExt]
  refine ⟨C.2.le.edgeSet_mono, C.2.finite_edgeSet, fun v ↦ ?_⟩
  rw [← finsum_edgeSet_eq_finsum (f := fun e ↦ graphicIncidenceMatrix G D v e *
      cycleChainExt G D C e) fun _ he ↦ C.2.le.edgeSet_mono <|
    support_cycleChainExt G D C ▸ (mul_ne_zero_iff.mp (Function.mem_support.mp he)).2]
  simpa [graphicIncidenceMatrix_apply] using sum_incidenceEntry_mul_cycleChain G D C v

/-- Every `cycleChainExt G D C` is primitive in `graphicChainGroup G D`. -/
theorem isPrimitiveChain_cycleChainExt (G : Graph V E) (D : G.Orientation) (C : CycleSubgraph G) :
    IsPrimitiveChain (graphicChainGroup G D) (cycleChainExt G D C) := by
  classical
  rw [isPrimitiveChain_iff, isElementaryChain_iff]
  refine ⟨⟨cycleChainExt_mem_graphicChainGroup G D C, fun h0 ↦ ?_, fun g hg hgne hsupp ↦ ?_⟩,
    fun e ↦ ?_⟩
  · obtain ⟨e, he⟩ := C.2.edgeSet_nonempty; exact cycleChain_ne_zero_iff.mpr he
      ((cycleChainExt_apply_mem G D C ⟨e, C.2.le.edgeSet_mono he⟩).symm.trans (congr_fun h0 e))
  · rw [support_cycleChainExt] at hsupp ⊢
    have hg1 := ((Matrix.mem_chainGroup_iff _ _ _).mp (graphicChainGroup_def G D ▸ hg)).1
    obtain ⟨k, hk⟩ := exists_zsmul_cycleChain_of_ker_incidenceEntry D C (fun _ heC ↦
      by_contra fun h0 ↦ heC (hsupp h0)) (ker_incidenceEntry_of_mem_graphicChainGroup hg)
    have hk0 : k ≠ 0 := fun hk0 ↦ hgne <| _root_.funext fun e ↦ if he : e ∈ E(G) then
      (by simpa [hk0] using congr_fun hk ⟨e, he⟩) else by_contra fun h0 ↦ he (hg1 h0)
    exact Subset.antisymm hsupp fun e heC ↦ Function.mem_support.mpr <|
      (congr_fun hk ⟨e, C.2.le.edgeSet_mono heC⟩ : g e = k * cycleChain G D C _) ▸
        mul_ne_zero hk0 (cycleChain_ne_zero_iff.mpr heC)
  · by_cases he : e ∈ E(G)
    · rw [cycleChainExt_apply_mem G D C ⟨e, he⟩]; by_cases heC : e ∈ E(C.1) <;>
        [exact .inr (cycleChain_mem_signs heC); exact .inl (cycleChain_apply_of_notMem heC)]
    · exact .inl (cycleChainExt_apply_notMem G D C he)

/-- `chainGroupMatroid E(G) (graphicChainGroup G D) = G.cycleMatroid`. -/
theorem chainGroupMatroid_graphicChainGroup_eq_cycleMatroid (G : Graph V E) [Finite V(G)]
    (D : G.Orientation) : chainGroupMatroid E(G) (graphicChainGroup G D) = G.cycleMatroid := by
  classical
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [chainGroupMatroid_indep_iff (isRegularChainGroup_graphicChainGroup G D),
    G.cycleMatroid_indep_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin ↦ ?_, fun hF f hf hsupp ↦ ?_⟩
  · by_contra hnotF; obtain ⟨u, p, hp⟩ := by simpa [isForest_def] using hnotF
    let q := p.mapLe restrict_le; have hq := hp.mapLe restrict_le
    let C : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm ⟨{e | e ∈ q.edges},
      G.cycleMatroid_isCircuit_iff.mpr ⟨u, q.support_subset_vertexSet_of_pos (Nat.pos_of_ne_zero
        fun hz ↦ hq.not_nil (Walk.length_eq_zero_iff.mp hz)) u q.start_mem_support, q, hq, rfl⟩⟩
    obtain ⟨e, he⟩ := C.2.edgeSet_nonempty
    exact Function.mem_support.mp (support_cycleChainExt G D C ▸ he)
      (congr_fun (hmin _ (cycleChainExt_mem_graphicChainGroup G D C) fun f hf ↦ by
        rw [support_cycleChainExt, cycleSubgraphCircuitEquiv_symm_apply, mem_ofPred_eq,
          Walk.edges_mapLe_eq_edges] at hf; exact (p.edges_subset_edgeSet hf).2) e)
  · have hg' := (Matrix.mem_chainGroup_iff _ _ _).mp (graphicChainGroup_def G D ▸ hf)
    have hη := eq_zero_of_ker_incidenceEntry_of_isForest D hg'.1 hg'.2.1 (hF.anti
      (G.restrict_mono_right hsupp)) (fun _ ↦ not_not.mp)
      (ker_incidenceEntry_of_mem_graphicChainGroup hf)
    exact _root_.funext fun e ↦ if he : e ∈ E(G) then congr_fun hη ⟨e, he⟩
      else by_contra fun h0 ↦ he (hg'.1 h0)

/-- `graphicChainGroup G D` is generated over `ℤ` by `cycleChainExt G D C`. -/
theorem closure_cycleChainExt_eq_graphicChainGroup (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (D : G.Orientation) :
    AddSubgroup.closure (Set.range (cycleChainExt G D)) = graphicChainGroup G D := by
  refine le_antisymm (by rw [AddSubgroup.closure_le]; rintro _ ⟨C, rfl⟩; exact
    cycleChainExt_mem_graphicChainGroup G D C) ?_
  have hN := isRegularChainGroup_graphicChainGroup G D
  rw [← hN.closure_isPrimitiveChain_eq (Set.toFinite E(G)), AddSubgroup.closure_le]; intro c hc
  let C : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm ⟨Function.support c,
    chainGroupMatroid_graphicChainGroup_eq_cycleMatroid G D ▸
      hN.isCircuit_of_isElementaryChain (isPrimitiveChain_iff.mp hc).1⟩
  rcases hN.eq_or_eq_neg_of_isPrimitiveChain_of_support_eq hc
      (isPrimitiveChain_cycleChainExt G D C)
      (by rw [support_cycleChainExt, cycleSubgraphCircuitEquiv_symm_apply]) with h | h <;> rw [h]
  exacts [AddSubgroup.subset_closure ⟨C, rfl⟩,
    AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨C, rfl⟩)]

/-- **Cycle-Orthogonality Characterization of Tensions (Kochol 2002, Proposition 2.2)**. -/
theorem mem_tensionSubgroup_iff_forall_cycleChain {A : Type*} [AddCommGroup A] {G : Graph V E}
    {D : G.Orientation} {t : E(G) → A} : t ∈ tensionSubgroup G D A ↔
      ∀ C : CycleSubgraph G, (∑ᶠ e : E(G), cycleChain G D C e • t e) = 0 := by
  rw [mem_tensionSubgroup_iff, isTension_iff]
  simp only [funext_iff, coboundary_apply, eq_comm (a := t _), Pi.zero_apply,
    ← inducedAssigning_eq_zero_iff_exists_coboundary, inducedAssigning_eq_zero_iff (G := G)]

/-- Any `A`-tension `f ∈ tensionSubgroup G D A` induces the zero assigning on `G`. -/
theorem inducedAssigning_eq_zero_of_mem_tensionSubgroup {A : Type*} [AddCommGroup A]
    {G : Graph V E} {D : G.Orientation} {f : E(G) → A} (hf : f ∈ tensionSubgroup G D A) :
    inducedAssigning G D f = 0 := _root_.funext fun C ↦
  (inducedAssigning_eq_zero_iff (G := G)).mpr (mem_tensionSubgroup_iff_forall_cycleChain.mp hf C)

/-- `Δ(G, A)` is the `A`-chain group generated by `Δ(G) = graphicBondChainGroup G D`. -/
theorem tensionSubgroup_iff_mem_groupChainSubgroup {A : Type*} [AddCommGroup A] {G : Graph V E}
    [Finite V(G)] [Finite E(G)] (D : G.Orientation) (t : E(G) → A) :
    t ∈ tensionSubgroup G D A ↔
      edgeExt G t ∈ groupChainSubgroup E(G) (graphicBondChainGroup G D) A := by
  classical
  refine ⟨fun ht ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := (mem_tensionSubgroup_iff G D t).mp ht; let _ := Fintype.ofFinite V(G)
    refine (show edgeExt G (coboundary G D c) = ∑ v : V(G), fun e : E ↦
        E(G).indicator (graphicIncidenceMatrix G D v) e • c v from _root_.funext fun e ↦ by
      by_cases he : e ∈ E(G)
      · simp [edgeExt_apply_mem G _ ⟨e, he⟩, coboundary_def, finsum_eq_sum_of_fintype,
          indicator_of_mem he, graphicIncidenceMatrix_apply_mem G D _ he]
      · simp [he]) ▸ AddSubgroup.sum_mem _ fun v _ ↦ smul_mem_groupChainSubgroup
      (Matrix.indicator_row_mem_rowSpanChainGroup (graphicIncidenceMatrix G D) E(G) v)
      support_indicator_subset (c v)
  · rw [groupChainSubgroup_def] at hg; rw [mem_tensionSubgroup_iff_forall_cycleChain]; intro C
    simp_rw [← edgeExt_apply_mem G t]; rw [← finsum_cycleChainExt_smul D C (edgeExt G t)]
    have hfs (k : E → A) :=
      hasFiniteSupport_smul_left ((support_cycleChainExt G D C).symm ▸ C.2.finite_edgeSet) k
    refine AddSubgroup.closure_induction (p := fun (g : E → A) _ ↦ (∑ᶠ e : E,
        cycleChainExt G D C e • g e) = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simp only [Pi.add_apply, smul_add]; rw [finsum_add_distrib
        (hfs x) (hfs y), hx, hy, add_zero])
      (fun _ _ ih ↦ by simp_rw [Pi.neg_apply, smul_neg, finsum_neg_distrib, ih, neg_zero]) hg
    rintro _ ⟨h, hh, a, rfl⟩
    have ho := (Matrix.mem_orthoChainGroup_iff _ _ _).mp
      ((graphicIncidenceMatrix G D).rowSpanChainGroup_le_orthoChainGroup (Set.toFinite E(G)) hh)
    rw [show (fun e : E ↦ cycleChainExt G D C e • E(G).indicator (fun x ↦ h x • a) e) =
        fun e ↦ (h e * cycleChainExt G D C e) • a from _root_.funext fun e ↦ by
      by_cases he : e ∈ E(G) <;> simp [he, mul_comm, ← mul_smul],
      ← finsum_smul' (ho.2.1.subset fun _ he ↦ (mul_ne_zero_iff.mp he).1) a,
      ho.2.2 _ (cycleChainExt_mem_graphicChainGroup G D C), zero_smul]

/-! ### 2. Theorem 3.1 Bridge and Graph--Matroid Correspondence -/

/-- Transport a graph cycle assigning `α : Assigning G` to `G.cycleMatroid`. -/
noncomputable def cycleMatroidAssigning (G : Graph V E) (α : Assigning G) :
    CircuitAssigning G.cycleMatroid := fun C ↦ α ((cycleSubgraphCircuitEquiv G).symm C)
lemma cycleMatroidAssigning_def (G : Graph V E) (α : Assigning G) :
    cycleMatroidAssigning G α = fun C ↦ α ((cycleSubgraphCircuitEquiv G).symm C) := by rfl
@[simp] lemma cycleMatroidAssigning_apply (G : Graph V E) (α : Assigning G) (C : CycleSubgraph G)
    (hC : G.cycleMatroid.IsCircuit E(C.1)) : cycleMatroidAssigning G α ⟨E(C.1), hC⟩ = α C :=
  congrArg α <| CycleSubgraph.ext_edgeSet (cycleSubgraphCircuitEquiv_symm_apply G ⟨E(C.1), hC⟩)
@[simp] lemma cycleMatroidAssigning_zero (G : Graph V E) :
    cycleMatroidAssigning G 0 = 0 := _root_.funext fun _ ↦ rfl

/-- Graph compatibility indicator $\delta(G, \alpha; X)$. -/
noncomputable def graphCompatDelta (G : Graph V E) (α : Assigning G) (X : Set E) : ℤ := by
  classical exact if (∀ C : CycleSubgraph G, E(C.1) ⊆ X → α C = 0) then 1 else 0
lemma graphCompatDelta_def (G : Graph V E) (α : Assigning G) (X : Set E) :
    graphCompatDelta G α X = @ite ℤ (∀ C : CycleSubgraph G, E(C.1) ⊆ X → α C = 0)
      (Classical.propDecidable _) 1 0 := by rfl
@[simp] lemma graphCompatDelta_eq_one_iff (G : Graph V E) (α : Assigning G) (X : Set E) :
    graphCompatDelta G α X = 1 ↔ ∀ C : CycleSubgraph G, E(C.1) ⊆ X → α C = 0 := by
  classical rw [graphCompatDelta_def]; split_ifs <;> simp_all
@[simp] lemma graphCompatDelta_eq_zero_iff (G : Graph V E) (α : Assigning G) (X : Set E) :
    graphCompatDelta G α X = 0 ↔ ∃ C : CycleSubgraph G, E(C.1) ⊆ X ∧ α C ≠ 0 := by
  classical rw [graphCompatDelta_def]; split_ifs with h <;> simp_all
lemma graphCompatDelta_eq_one_iff_isAlphaCompatible (G : Graph V E) (α : Assigning G)
    (X : Set E) : graphCompatDelta G α X = 1 ↔
      IsAlphaCompatible (G.restrict X) (restrictAssigning restrict_le α) :=
  (graphCompatDelta_eq_one_iff G α X).trans isAlphaCompatible_restrict_iff_forall.symm

/-- Equation `\eqref{A3=B3}`: $\delta(G, \alpha; X) = \delta(M(G), \alpha; X)$. -/
theorem graphCompatDelta_eq_compatIndicator (G : Graph V E) (α : Assigning G) (X : Set E) :
    graphCompatDelta G α X = compatIndicator G.cycleMatroid (cycleMatroidAssigning G α) X := by
  rcases compatIndicator_eq_zero_or_one G.cycleMatroid (cycleMatroidAssigning G α) X with h | h
  · obtain ⟨S, hSX, hne⟩ := (compatIndicator_eq_zero_iff _ _ _).mp h
    rw [h, graphCompatDelta_eq_zero_iff]; exact ⟨_, by simpa using hSX, hne⟩
  · rw [h, graphCompatDelta_eq_one_iff]; exact fun C hCX ↦ by
      simpa using (compatIndicator_eq_one_iff _ _ _).mp h
        ⟨E(C.1), (isCycleSubgraph_iff_isCircuit.mp C.2).1⟩ hCX

/-- Additive homomorphism `graphicChainGroup G D →+ A` sending `g` to `-(∑ᶠ e, g e • f e)`. -/
noncomputable def inducedChainHom (G : Graph V E) (D : G.Orientation) {A : Type*} [AddCommGroup A]
    (f : E(G) → A) : graphicChainGroup G D →+ A where
  toFun g := -(∑ᶠ e : E(G), g.1 e.1 • f e)
  map_zero' := by simp
  map_add' g₁ g₂ := by
    have hfs (g : graphicChainGroup G D) := hasFiniteSupport_smul_left
      (((Matrix.mem_chainGroup_iff _ _ _).mp g.2).2.1.preimage Subtype.val_injective.injOn) f
    simp only [AddSubgroup.coe_add, Pi.add_apply, add_smul]
    rw [finsum_add_distrib (hfs g₁) (hfs g₂), neg_add]
@[simp] lemma inducedChainHom_apply (G : Graph V E) (D : G.Orientation) {A : Type*}
    [AddCommGroup A] (f : E(G) → A) (g : graphicChainGroup G D) :
    inducedChainHom G D f g = -(∑ᶠ e : E(G), g.1 e.1 • f e) := by rfl
/-- Value of `inducedChainHom G D f` on the cycle chain `cycleChainExt G D C`. -/
theorem inducedChainHom_apply_cycleChainExt (G : Graph V E) (D : G.Orientation)
    {A : Type*} [AddCommGroup A] (f : E(G) → A) (C : CycleSubgraph G) :
    inducedChainHom G D f ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
      -(∑ᶠ e : E(G), cycleChain G D C e • f e) := by simp [cycleChainExt_apply_mem]

/-- Existence of a homomorphism `graphicChainGroup G D →+ A` matching `-f` on all cycle chains. -/
theorem inducedAssigning_hom_exists (G : Graph V E) (D : G.Orientation) {A : Type*}
    [AddCommGroup A] (f : E(G) → A) :
    ∃ ψ : graphicChainGroup G D →+ A, ∀ C : CycleSubgraph G,
      ψ ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
        -(∑ᶠ e : E(G), cycleChain G D C e • f e) :=
  ⟨inducedChainHom G D f, inducedChainHom_apply_cycleChainExt G D f⟩

/-- Any `ψ` matching `f` on cycle chains induces `cycleMatroidAssigning G` of `f`. -/
theorem inducedAssigning_eq_homCircuitAssigning {A : Type*} [AddCommGroup A] {G : Graph V E}
    [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A)
    (ψ : graphicChainGroup G D →+ A) (hψ : ∀ C : CycleSubgraph G,
      ψ ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
        -(∑ᶠ e : E(G), cycleChain G D C e • f e))
    (C : {C : Set E // G.cycleMatroid.IsCircuit C}) :
    homCircuitAssigning (isRegularChainGroup_graphicChainGroup G D) (Set.toFinite E(G)) ψ
      ⟨C.1, (chainGroupMatroid_graphicChainGroup_eq_cycleMatroid G D).symm ▸ C.2⟩ =
        cycleMatroidAssigning G (inducedAssigning G D f) C := by
  let Cg : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm C
  refine fin2_eq_of_eq_zero_iff ?_
  rw [homCircuitAssigning_eq_zero_iff _ (Set.toFinite E(G)) ψ _
    (isPrimitiveChain_cycleChainExt G D Cg)
    (by rw [support_cycleChainExt, cycleSubgraphCircuitEquiv_symm_apply]),
    hψ Cg, neg_eq_zero, cycleMatroidAssigning_def, ← inducedAssigning_eq_zero_iff]

/-- Admissible assignings on a finite multigraph transport to `G.cycleMatroid`. -/
theorem IsHomogeneousAssigning.of_isAdmissible {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α) :
    IsHomogeneousAssigning G.cycleMatroid (cycleMatroidAssigning G α) := by
  obtain ⟨D, A, _, _, hA⟩ := (isAdmissible_def G α).mp hα
  obtain ⟨f, rfl⟩ := (isAdmissibleFor_iff G D A α).mp hA
  exact IsHomogeneousAssigning.of_hom_eq (isRegularChainGroup_graphicChainGroup G D)
    (Set.toFinite E(G)) (inducedChainHom G D f)
    (chainGroupMatroid_graphicChainGroup_eq_cycleMatroid G D)
    (inducedAssigning_eq_homCircuitAssigning D f _ (inducedChainHom_apply_cycleChainExt G D f))

private lemma assigningPoly_congr_matroid {α : Type*} {M₁ M₂ : Matroid α} (hM : M₁ = M₂)
    {α₁ : CircuitAssigning M₁} {α₂ : CircuitAssigning M₂}
    (hα : ∀ C : {C : Set α // M₂.IsCircuit C}, α₁ ⟨C.1, hM ▸ C.2⟩ = α₂ C) :
    assigningPoly M₁ α₁ = assigningPoly M₂ α₂ := by subst hM; exact congrArg _ (_root_.funext hα)

/-- **Kochol (2024) Theorem 1 (`\label{Kochol-Result1}`)**: evaluation at `|A|`. -/
theorem kochol_assigningPoly_thm1_eval {α : Type u} {M : Matroid α} {α₀ : CircuitAssigning M}
    {E : Set α} {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) (hE : E.Finite)
    {A : Type*} [AddCommGroup A] [Finite A] (ψ : N →+ A) (hM : chainGroupMatroid E N = M)
    (hα : ∀ C : {C : Set α // M.IsCircuit C},
      homCircuitAssigning hN hE ψ ⟨C.1, hM ▸ C.2⟩ = α₀ C) :
    (assigningPoly M α₀).eval (Nat.card A : ℤ) = ((properHomChainSet E N ψ).ncard : ℤ) :=
  assigningPoly_congr_matroid hM hα ▸ assigningPoly_eval_eq_ncard_properHomChainSet hN hE ψ

/-- **Kochol (2024) Theorem 1 (`\label{Kochol-Result1}`)**: degree, vanishing, recurrences. -/
theorem kochol_assigningPoly_thm1 {α : Type u} {M : Matroid α} [M.Finite]
    {α₀ : CircuitAssigning M} (hα : IsHomogeneousAssigning M α₀) :
    (IsProperAssigning M α₀ → (assigningPoly M α₀).natDegree = M.rank ∧
      (assigningPoly M α₀).leadingCoeff = 1) ∧
    (¬ IsProperAssigning M α₀ → assigningPoly M α₀ = 0) ∧
    (∀ e : α, IsHomogeneousAssigning (M ＼ {e}) (deleteElemAssigning M e α₀) ∧
      IsHomogeneousAssigning (M ／ {e}) (contractElemAssigning M e α₀)) ∧
    (M.E = ∅ → assigningPoly M α₀ = 1) ∧
    (∀ e : α, M.IsColoop e → assigningPoly M α₀ =
      (Polynomial.X - 1) * assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀)) ∧
    (∀ e : α, (hl : M.IsLoop e) → assigningPoly M α₀ =
      ((α₀ ⟨{e}, singleton_isCircuit.mpr hl⟩ : ℕ) : ℤ) •
        assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀)) ∧
    (∀ e ∈ M.E, ¬ M.IsLoop e → ¬ M.IsColoop e →
      assigningPoly M α₀ = assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀) -
        assigningPoly (M ／ {e}) (contractElemAssigning M e α₀)) :=
  ⟨fun hp ↦ ⟨hp.natDegree_assigningPoly, hp.leadingCoeff_assigningPoly⟩,
   assigningPoly_eq_zero_of_not_isProperAssigning hα,
   fun e ↦ ⟨hα.deleteElem e, hα.contractElem e⟩,
   fun hE ↦ assigningPoly_eq_one_of_ground_empty hE α₀, fun _ he ↦ he.assigningPoly_eq α₀,
   fun _ hl ↦ hl.assigningPoly_eq α₀,
   fun _ he hnl hnc ↦ hα.assigningPoly_eq_delete_sub_contract he hnl hnc⟩

/-! ### 3. Lemmas 3.3--3.4 and Corollary 3.2 -/

/-- The set $A_f[G]$ of nowhere-zero `g : E(G) → A` with `g + f ∈ tensionSubgroup G D A`. -/
def properTensionDiffSet {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) : Set (E(G) → A) :=
  {g : E(G) → A | (∀ e : E(G), g e ≠ 0) ∧ g + f ∈ tensionSubgroup G D A}
lemma properTensionDiffSet_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) : properTensionDiffSet G D f =
      {g : E(G) → A | (∀ e : E(G), g e ≠ 0) ∧ g + f ∈ tensionSubgroup G D A} := by rfl
@[simp, grind =] lemma mem_properTensionDiffSet_iff {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (f g : E(G) → A) : g ∈ properTensionDiffSet G D f ↔
      (∀ e : E(G), g e ≠ 0) ∧ g + f ∈ tensionSubgroup G D A := by rfl

/-- **Lemma 3.3 (`\label{Bijection}`)**: `fTensionSet G D f ≃ properTensionDiffSet G D f`. -/
def fTensionEquiv {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) : fTensionSet G D f ≃ properTensionDiffSet G D f where
  toFun t := ⟨t.1 - f, fun e ↦ sub_ne_zero.mpr (t.2.2 e), by
    simpa [sub_add_cancel] using (mem_tensionSubgroup_iff G D t.1).mpr t.2.1⟩
  invFun g := ⟨g.1 + f, (mem_tensionSubgroup_iff G D (g.1 + f)).mp g.2.2, fun e he ↦
    g.2.1 e (by simpa [Pi.add_apply] using congrArg (· - f e) he)⟩
  left_inv t := Subtype.ext (sub_add_cancel t.1 f)
  right_inv g := Subtype.ext (add_sub_cancel_right g.1 f)
@[simp, grind =] lemma fTensionEquiv_apply {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (f : E(G) → A) (t : fTensionSet G D f) :
    (fTensionEquiv G D f t).1 = t.1 - f := by rfl
@[simp, grind =] lemma fTensionEquiv_symm_apply {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (f : E(G) → A) (g : properTensionDiffSet G D f) :
    ((fTensionEquiv G D f).symm g).1 = g.1 + f := by rfl

/-- **Lemma 3.4 (`\label{A1=B1}`, membership)**: characterizes
`properHomChainSet E(G) (graphicChainGroup G D) ψ` via `properTensionDiffSet G D f`. -/
theorem mem_properHomChainSet_graphicChainGroup_iff {A : Type*} [AddCommGroup A] {G : Graph V E}
    [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A)
    (ψ : graphicChainGroup G D →+ A) (hψ : ∀ C : CycleSubgraph G,
      ψ ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
        -(∑ᶠ e : E(G), cycleChain G D C e • f e)) (g : E → A) :
    g ∈ properHomChainSet E(G) (graphicChainGroup G D) ψ ↔
      Function.support g = E(G) ∧ (fun e : E(G) ↦ g e.1) ∈ properTensionDiffSet G D f := by
  rw [mem_properHomChainSet_iff, mem_properTensionDiffSet_iff]
  refine ⟨fun ⟨hsupp, hall⟩ ↦ ⟨hsupp, fun e ↦ Function.mem_support.mp (hsupp.symm ▸ e.2), ?_⟩,
    fun ⟨hsupp, _, hmem⟩ ↦ ⟨hsupp, fun h ↦ ?_⟩⟩
  · rw [mem_tensionSubgroup_iff_forall_cycleChain]; intro C
    have hC := hall ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩
    have hfs (k : E(G) → A) := hasFiniteSupport_smul_left (hasFiniteSupport_cycleChain G D C) k
    rw [finsum_cycleChainExt_smul] at hC; simp_rw [Pi.add_apply, smul_add]
    rw [finsum_add_distrib (hfs _) (hfs f), hC, hψ C, neg_add_cancel]
  · have hcyc := mem_tensionSubgroup_iff_forall_cycleChain.mp hmem
    have hgen := closure_cycleChainExt_eq_graphicChainGroup G D
    have hfs {k : E → ℤ} (hk : k ∈ AddSubgroup.closure (Set.range (cycleChainExt G D))) :=
      hasFiniteSupport_smul_left ((Matrix.mem_chainGroup_iff _ _ _).mp (hgen ▸ hk)).2.1 g
    refine AddSubgroup.closure_induction (p := fun k hk ↦ (∑ᶠ e : E, k e • g e) =
        ψ ⟨k, hgen ▸ hk⟩) ?_
      (by simp only [Pi.zero_apply, zero_zsmul, finsum_zero]; exact (map_zero ψ).symm)
      (fun x y hx hy ihx ihy ↦ by simp only [Pi.add_apply, add_smul]; rw [finsum_add_distrib
        (hfs hx) (hfs hy), ihx, ihy, ← map_add]; rfl)
      (fun _ _ ih ↦ by simp [neg_smul, finsum_neg_distrib, ih, ← map_neg]; rfl) (hgen.symm ▸ h.2)
    rintro _ ⟨C, rfl⟩
    have hfsC (k : E(G) → A) := hasFiniteSupport_smul_left (hasFiniteSupport_cycleChain G D C) k
    rw [finsum_cycleChainExt_smul, hψ C]; refine eq_neg_of_add_eq_zero_left ?_
    rw [← finsum_add_distrib (hfsC _) (hfsC f)]; simpa [smul_add] using hcyc C

/-- **Lemma 3.4 (`\label{A1=B1}`)**: `properHomChainSet`--`properTensionDiffSet` bijection. -/
noncomputable def properHomChainSet_graphicChainGroup_equiv {A : Type*} [AddCommGroup A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A)
    (ψ : graphicChainGroup G D →+ A) (hψ : ∀ C : CycleSubgraph G,
      ψ ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
        -(∑ᶠ e : E(G), cycleChain G D C e • f e)) :
    ↥(properHomChainSet E(G) (graphicChainGroup G D) ψ) ≃ ↥(properTensionDiffSet G D f) where
  toFun g := ⟨_, ((mem_properHomChainSet_graphicChainGroup_iff D f ψ hψ g.1).mp g.2).2⟩
  invFun g := ⟨edgeExt G g.1, (mem_properHomChainSet_graphicChainGroup_iff D f ψ hψ _).mpr
    ⟨by ext e; by_cases he : e ∈ E(G)
        · simp [edgeExt_apply_mem G g.1 ⟨e, he⟩, g.2.1 ⟨e, he⟩, he]
        · simp [he], by simp [g.2]⟩⟩
  left_inv g := by
    classical
    have hsupp := ((mem_properHomChainSet_iff _ _ ψ g.1).mp g.2).1
    exact Subtype.ext <| _root_.funext fun e ↦ if he : e ∈ E(G) then edgeExt_apply_mem G _ ⟨e, he⟩
      else (edgeExt_apply_notMem G _ he).trans (Function.notMem_support.mp (hsupp.symm ▸ he)).symm
  right_inv g := Subtype.ext <| _root_.funext (edgeExt_apply_mem G g.1)

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: `|A| ^ c(G)` coboundary fiber count. -/
theorem ncard_coboundary_fiber_of_mem_fTensionSet {A : Type*} [AddCommGroup A]
    {G : Graph V E} [Finite V(G)] (D : G.Orientation) (f : E(G) → A)
    (t : fTensionSet G D f) :
    {c : V(G) → A | IsGroupColoring G D f c ∧ coboundary G D c = t.1}.ncard =
      (Nat.card A) ^ G.componentCount := by
  obtain ⟨c₀, hc₀⟩ := t.2.1
  rw [← Nat.card_coe_set_eq, Nat.card_congr (α := ↥{c : V(G) → A | IsGroupColoring G D f c ∧
      coboundary G D c = t.1}) (β := ↥(coboundarySolutionSet G D (0 : E(G) → A) Set.univ))
    { toFun := fun c ↦ ⟨c.1 - c₀, mem_coboundarySolutionSet_iff.mpr fun e _ ↦ by
        rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, ← coboundary_apply, ← coboundary_apply,
          congr_fun c.2.2 e, ← congr_fun hc₀ e, sub_self, Pi.zero_apply]⟩
      invFun := fun c ↦ ⟨c.1 + c₀,
        let hc (e : E(G)) := mem_coboundarySolutionSet_iff.mp c.2 e (mem_univ e.1)
        ⟨(isGroupColoring_iff G D f _).mpr fun e ↦ by
           simpa [hc₀, add_sub_add_comm, hc e] using t.2.2 e,
         _root_.funext fun e ↦ by simp [hc₀, hc e, add_sub_add_comm]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (sub_add_cancel _ _)
      right_inv := fun _ ↦ Subtype.ext (add_sub_cancel_right _ _) },
    Nat.card_coe_set_eq, ncard_coboundarySolutionSet_of_isAlphaCompatible D 0 (by simp),
    show G.restrict Set.univ = G from Graph.ext (by simp) fun _ _ _ ↦ by simp]

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: `P_c = |A| ^ c(G) * |Δ_f|`. -/
theorem groupColoringCount_eq_card_pow_mul_fTensionCount {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A) :
    groupColoringCount G D f = (Nat.card A) ^ G.componentCount * fTensionCount G D f := by
  classical
  have hfinC : ({c : V(G) → A | IsGroupColoring G D f c}).Finite := Set.toFinite _
  have hfinT : (fTensionSet G D f).Finite := Set.toFinite _
  let S := hfinC.toFinset; let T := hfinT.toFinset
  have hmaps : ∀ c ∈ S, coboundary G D c ∈ T := fun c hc ↦ hfinT.mem_toFinset.mpr ⟨⟨c, rfl⟩,
    fun e ↦ by simpa [coboundary_apply] using
      (isGroupColoring_iff G D f c).mp (mem_ofPred_eq.mp (hfinC.mem_toFinset.mp hc)) e⟩
  have hfib : ∀ t ∈ T, (S.filter (coboundary G D · = t)).card =
      (Nat.card A) ^ G.componentCount := fun t ht ↦ by
    rw [← ncard_coe_finset, Finset.coe_filter]
    simp only [S, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ncard_coboundary_fiber_of_mem_fTensionSet D f ⟨t, hfinT.mem_toFinset.mp ht⟩
  rw [groupColoringCount_def, fTensionCount_def, ncard_eq_toFinset_card _ hfinC,
    ncard_eq_toFinset_card _ hfinT, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma cycleMatroid_restrict_rk_eq {G : Graph V E} [Finite V(G)] {S : Set E}
    (hS : S ⊆ E(G)) : G.cycleMatroid.rk S = V(G).ncard - (G.restrict S).componentCount := by
  have _ : Finite V(G.restrict S) := by simpa using ‹Finite V(G)›
  have h := (G.cycleMatroid ↾ S).rk_ground
  rw [restrict_ground_eq, G.cycleMatroid.restrict_rk_eq Subset.rfl, ← G.cycleMatroid_restrict hS,
    cycleMatroid_rank_eq, vertexSet_restrict] at h; exact h

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: `τ(G, α) = assigningPoly M(G) α`. -/
theorem tensionAssigningPoly_eq_assigningPoly {G : Graph V E} [Finite V(G)]
    (α : Assigning G) :
    tensionAssigningPoly G α = assigningPoly G.cycleMatroid (cycleMatroidAssigning G α) := by
  let F : Set E → Polynomial ℤ := fun S ↦ compatIndicator G.cycleMatroid
    (cycleMatroidAssigning G α) S • (-1 : Polynomial ℤ) ^ S.ncard *
      Polynomial.X ^ G.cycleMatroid.corank S
  rw [tensionAssigningPoly_eq_finsum_edgeSubset, show (fun S : {S : Set E // S ⊆ E(G) ∧
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)} ↦
        (-1 : Polynomial ℤ) ^ S.1.ncard *
          Polynomial.X ^ (graphRank G - (V(G).ncard - (G.restrict S.1).componentCount))) =
      fun S ↦ F S.1 from _root_.funext fun S ↦ by
    simp [F, (graphCompatDelta_eq_compatIndicator G α S.1).symm.trans
      ((graphCompatDelta_eq_one_iff_isAlphaCompatible G α S.1).mpr S.2.2), corank_def,
      ← graphRank_eq_cycleMatroid_rank, cycleMatroid_restrict_rk_eq S.2.1],
    finsum_subtype_eq_finsum_cond, assigningPoly_def, G.cycleMatroid_ground,
    finsum_subtype_eq_finsum_cond (f := F)]
  refine finsum_mem_inter_support_eq' F {S | S ⊆ E(G) ∧
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)} {S | S ⊆ E(G)}
    fun S hS ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, isAlphaCompatible_restrict_iff_forall.mpr fun C hCS ↦
      by_contra fun hne ↦ hS (by simp [F, ← graphCompatDelta_eq_compatIndicator,
        (graphCompatDelta_eq_zero_iff G α S).mpr ⟨C, hCS, hne⟩])⟩⟩

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: `τ(G, α_{D,f}) = assigningPoly`. -/
theorem tensionAssigningPoly_eq_assigningPoly_hom {A : Type*} [AddCommGroup A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A)
    (ψ : graphicChainGroup G D →+ A) (hψ : ∀ C : CycleSubgraph G,
      ψ ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
        -(∑ᶠ e : E(G), cycleChain G D C e • f e)) :
    tensionAssigningPoly G (inducedAssigning G D f) =
      assigningPoly (chainGroupMatroid E(G) (graphicChainGroup G D))
        (homCircuitAssigning (isRegularChainGroup_graphicChainGroup G D) (Set.toFinite E(G)) ψ) :=
  (tensionAssigningPoly_eq_assigningPoly _).trans (assigningPoly_congr_matroid
    (chainGroupMatroid_graphicChainGroup_eq_cycleMatroid G D)
    (inducedAssigning_eq_homCircuitAssigning D f ψ hψ)).symm

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: evaluation chain at `k = |A|`. -/
theorem assigningPoly_eval_eq_fTensionCount {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A)
    (ψ : graphicChainGroup G D →+ A) (hψ : ∀ C : CycleSubgraph G,
      ψ ⟨cycleChainExt G D C, cycleChainExt_mem_graphicChainGroup G D C⟩ =
        -(∑ᶠ e : E(G), cycleChain G D C e • f e)) :
    let p := assigningPoly (chainGroupMatroid E(G) (graphicChainGroup G D))
      (homCircuitAssigning (isRegularChainGroup_graphicChainGroup G D) (Set.toFinite E(G)) ψ)
    (tensionAssigningPoly G (inducedAssigning G D f)).eval (Nat.card A : ℤ) =
      p.eval (Nat.card A : ℤ) ∧
    p.eval (Nat.card A : ℤ) = ((properHomChainSet E(G) (graphicChainGroup G D) ψ).ncard : ℤ) ∧
    ((properHomChainSet E(G) (graphicChainGroup G D) ψ).ncard : ℤ) =
      (fTensionCount G D f : ℤ) :=
  ⟨congrArg (Polynomial.eval _) (tensionAssigningPoly_eq_assigningPoly_hom D f ψ hψ),
   assigningPoly_eval_eq_ncard_properHomChainSet (isRegularChainGroup_graphicChainGroup G D)
     (Set.toFinite E(G)) ψ, by
    congr 1; simpa only [fTensionCount_def, Nat.card_coe_set_eq] using Nat.card_congr
      ((properHomChainSet_graphicChainGroup_equiv D f ψ hψ).trans (fTensionEquiv G D f).symm)⟩

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: evaluation at `|A|` equals `|Δ_f|`. -/
theorem tensionAssigningPoly_eval_eq_fTensionCount {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] {D : G.Orientation} {f : E(G) → A}
    {α : Assigning G} (hf : inducedAssigning G D f = α) :
    (tensionAssigningPoly G α).eval (Nat.card A : ℤ) = (fTensionCount G D f : ℤ) := by
  subst hf; obtain ⟨ψ, hψ⟩ := inducedAssigning_hom_exists G D f
  have h := assigningPoly_eval_eq_fTensionCount D f ψ hψ; exact h.1.trans (h.2.1.trans h.2.2)

/-- Properness equivalence for `cycleMatroidAssigning G α`. -/
theorem isProperAssigning_cycleMatroidAssigning_iff {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α) :
    IsProperAssigning G.cycleMatroid (cycleMatroidAssigning G α) ↔
      ∀ (e : E) (v : V) (hl : G.IsLoopAt e v), α (loopCycleSubgraph hl) = 1 := by
  have hlp {e v} (hl : G.IsLoopAt e v) (hc : G.cycleMatroid.IsCircuit {e}) :
      cycleMatroidAssigning G α ⟨{e}, hc⟩ = α (loopCycleSubgraph hl) :=
    congrArg α <| CycleSubgraph.ext_edgeSet
      ((cycleSubgraphCircuitEquiv_symm_apply G ⟨{e}, hc⟩).trans
        (edgeSet_loopCycleSubgraph hl).symm)
  rw [isProperAssigning_iff, and_iff_right (IsHomogeneousAssigning.of_isAdmissible hα)]
  refine ⟨fun h e v hl ↦ ?_, fun h e hl ↦ ?_⟩
  · simpa [hlp hl] using h e (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨v, hl⟩)
  · obtain ⟨v, hv⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl
    simpa [hlp hv] using h e v hv

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: monic of degree `graphRank G`. -/
theorem natDegree_tensionAssigningPoly_eq_graphRank {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α)
    (hloop : ∀ (e : E) (v : V) (hl : G.IsLoopAt e v), α (loopCycleSubgraph hl) = 1) :
    (tensionAssigningPoly G α).natDegree = graphRank G ∧
      (tensionAssigningPoly G α).leadingCoeff = 1 :=
  have hp := (isProperAssigning_cycleMatroidAssigning_iff hα).mpr hloop
  tensionAssigningPoly_eq_assigningPoly α ▸
    ⟨hp.natDegree_assigningPoly.trans (graphRank_eq_cycleMatroid_rank G).symm,
      hp.leadingCoeff_assigningPoly⟩

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: vanishes if `α = 0` on any loop. -/
theorem tensionAssigningPoly_eq_zero_of_isLoopAt_eq_zero {G : Graph V E} [Finite V(G)]
    [Finite E(G)] {α : Assigning G} (hα : IsAdmissible G α) {e : E} {v : V}
    (hl : G.IsLoopAt e v) (h0 : α (loopCycleSubgraph hl) = 0) :
    tensionAssigningPoly G α = 0 :=
  tensionAssigningPoly_eq_assigningPoly α ▸
    assigningPoly_eq_zero_of_not_isProperAssigning (IsHomogeneousAssigning.of_isAdmissible hα)
      fun hp ↦ zero_ne_one <| h0 ▸ (isProperAssigning_cycleMatroidAssigning_iff hα).mp hp e v hl

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: `1` when `E(G) = ∅`. -/
theorem tensionAssigningPoly_of_edgeSet_eq_empty {G : Graph V E} [Finite V(G)]
    (hE : E(G) = ∅) (α : Assigning G) : tensionAssigningPoly G α = 1 :=
  mul_left_cancel₀ (pow_ne_zero G.componentCount Polynomial.X_ne_zero) <| by
    rw [← cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly,
      cycleAssigningPoly_of_edgeSet_eq_empty hE α, mul_one,
      show G = Graph.noEdge V(G) E from Graph.ext rfl fun e _ _ ↦ by
        simpa using fun h ↦ absurd h.edge_mem (hE ▸ notMem_empty e),
      componentCount_noEdge, vertexSet_noEdge]

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: bridge recurrence `(X - 1) * τ(G - e)`. -/
theorem tensionAssigningPoly_of_isBridge {G : Graph V E} [Finite V(G)] [Finite E(G)] {e : E}
    (hb : G.IsBridge e) (α : Assigning G) :
    tensionAssigningPoly G α = (Polynomial.X - 1) *
      tensionAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) :=
  mul_left_cancel₀ (pow_ne_zero G.componentCount Polynomial.X_ne_zero) <| by
    rw [← mul_left_comm, ← cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly,
      cycleAssigningPoly_of_isBridge_eq_mul_tensionAssigningPoly hb α]; ring

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: loop recurrence `α(e) • τ(G - e)`. -/
theorem tensionAssigningPoly_of_isLoopAt {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {e : E} {v : V} (hl : G.IsLoopAt e v) (α : Assigning G) :
    tensionAssigningPoly G α = ((α (loopCycleSubgraph hl) : ℕ) : ℤ) •
      tensionAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) :=
  have _ : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
  mul_left_cancel₀ (pow_ne_zero G.componentCount Polynomial.X_ne_zero) <| by
    rw [← cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly,
      cycleAssigningPoly_of_isLoopAt hl α,
      ← G.componentCount_deleteEdges_of_not_isBridge (Graph.IsLoopAt.not_isBridge hl),
      cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly, zsmul_eq_mul, zsmul_eq_mul]; ring

/-- **Corollary 3.2 (`\label{f-Tension-Polynomial}`)**: deletion--contraction recurrence. -/
theorem tensionAssigningPoly_eq_delete_sub_contract {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {e : E} (he : e ∈ E(G)) (hnl : ∀ v, ¬ G.IsLoopAt e v) (hb : ¬ G.IsBridge e)
    {α : Assigning G} (hα : IsAdmissible G α) :
    tensionAssigningPoly G α =
      tensionAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) -
        tensionAssigningPoly (G.contractEdges {e}) (contractEdgeAssigning G e α) := by
  have _ : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
  have _ : Finite E(G.deleteEdges {e}) := by rw [edgeSet_deleteEdges]; infer_instance
  have _ : Finite V(G.contractEdges {e}) :=
    vertexSet_contractEdges G {e} ▸ (Set.toFinite V(G)).image _ |>.to_subtype
  have _ : Finite E(G.contractEdges {e}) := by rw [edgeSet_contractEdges]; infer_instance
  rw [tensionAssigningPoly_eq_assigningPoly, tensionAssigningPoly_eq_assigningPoly,
    tensionAssigningPoly_eq_assigningPoly, (IsHomogeneousAssigning.of_isAdmissible
      hα).assigningPoly_eq_delete_sub_contract (G.cycleMatroid_ground ▸ he)
      (G.cycleMatroid_isLoop_iff_exists_isLoopAt.not.mpr fun ⟨v, hv⟩ ↦ hnl v hv)
      (G.cycleMatroid_isColoop_iff.not.mpr hb)]
  refine congrArg₂ (· - ·) (assigningPoly_congr_matroid (G.cycleMatroid_deleteEdges {e}).symm
    fun C ↦ ?_) (assigningPoly_congr_matroid (G.cycleMatroid_contractEdges {e}).symm fun C ↦ ?_)
  · simp only [deleteElemAssigning_apply, cycleMatroidAssigning_def, deleteEdgeAssigning_apply]
    exact congrArg α <| CycleSubgraph.ext_edgeSet (by simp)
  · simp only [cycleMatroidAssigning_def]
    by_cases hC : G.cycleMatroid.IsCircuit C.1
    · rw [contractElemAssigning_of_isCircuit _ _ _ hC,
        contractEdgeAssigning_of_isCircuit ((cycleSubgraphCircuitEquiv_symm_apply _ C).symm ▸ hC)]
      exact congrArg α <| CycleSubgraph.ext_edgeSet (by simp)
    · have hC2 : (G.cycleMatroid ／ {e}).IsCircuit C.1 := by
        rw [← G.cycleMatroid_contractEdges {e}]; exact C.2
      have hins : G.cycleMatroid.IsCircuit (insert e C.1) := by
        obtain ⟨C₀, hC₀, h1, h2⟩ := hC2.exists_subset_isCircuit_of_contract
        have heC₀ : e ∈ C₀ := by_contra fun he0 ↦ hC ((Subset.antisymm (fun z hz ↦
          (h2 hz).resolve_right fun h ↦ he0 (mem_singleton_iff.mp h ▸ hz)) h1) ▸ hC₀)
        exact (Subset.antisymm (fun x hx ↦ (h2 hx).elim (mem_insert_of_mem e) fun h ↦
          mem_singleton_iff.mp h ▸ mem_insert e C.1) (insert_subset heC₀ h1)) ▸ hC₀
      rw [contractElemAssigning_of_insert_isCircuit _ _ _ hins,
        contractEdgeAssigning_of_insert_isCircuit
          (cycleSubgraphCircuitEquiv_symm_apply _ C ▸ hins)]
      exact congrArg α <| CycleSubgraph.ext_edgeSet (by simp)

/-! ### 4. Theorem 3.5 Bridge, Dual-Order-Compatible Subsets, and Corollary 3.6 -/

/-- **Kochol (2024) Theorem 2 (`\label{Linear-Ordering}`)**: dual-order-compatible expansion. -/
theorem kochol_assigningPoly_linearOrdering_thm2 {α : Type u} {M : Matroid α} [M.Finite]
    [LinearOrder α] {α₀ : CircuitAssigning M} (hα : IsHomogeneousAssigning M α₀) :
    assigningPoly M α₀ = ∑ᶠ X : {X : Set α // M.IsDualOrderCompatible X},
      compatIndicator M α₀ X.1 • (-1 : Polynomial ℤ) ^ X.1.ncard *
        (Polynomial.X - 1) ^ (M ／ X.1).rank := hα.assigningPoly_eq_sum_isDualOrderCompatible

/-- The collection $\mathcal{E}(G, \prec)$ of dual-order-compatible edge subsets of `G`. -/
def dualOrderCompatibleSubsets (G : Graph V E) [LinearOrder E] : Set (Set E) :=
  {X : Set E | X ⊆ E(G) ∧ ∀ B : Set E, ∀ m : E, G.IsBond B → IsLeast B m → X ∩ B ≠ {m}}
lemma dualOrderCompatibleSubsets_def (G : Graph V E) [LinearOrder E] :
    dualOrderCompatibleSubsets G = {X : Set E | X ⊆ E(G) ∧
      ∀ B : Set E, ∀ m : E, G.IsBond B → IsLeast B m → X ∩ B ≠ {m}} := by rfl
@[simp, grind =] lemma mem_dualOrderCompatibleSubsets_iff (G : Graph V E) [LinearOrder E]
    (X : Set E) : X ∈ dualOrderCompatibleSubsets G ↔
      X ⊆ E(G) ∧ ∀ B : Set E, ∀ m : E, G.IsBond B → IsLeast B m → X ∩ B ≠ {m} := by rfl

/-- Equation `\eqref{A2=B2}`: $\mathcal{E}(G, \prec) = \mathcal{E}(M(G), \prec)$. -/
theorem mem_dualOrderCompatibleSubsets_iff_isDualOrderCompatible (G : Graph V E) [LinearOrder E]
    (X : Set E) : X ∈ dualOrderCompatibleSubsets G ↔ G.cycleMatroid.IsDualOrderCompatible X := by
  rw [mem_dualOrderCompatibleSubsets_iff, isDualOrderCompatible_iff, isOrderCompatible_iff,
    dual_ground, G.cycleMatroid_ground]
  simp only [← G.bondMatroid_def, G.bondMatroid_isCircuit_iff]

/-- **Corollary 3.6 (`\label{Other-Expression}`)**: dual-order-compatible `τ(G, α)` expansion. -/
theorem tensionAssigningPoly_eq_sum_dualOrderCompatible {G : Graph V E} [Finite V(G)]
    [Finite E(G)] [LinearOrder E] {α : Assigning G} (hα : IsAdmissible G α) :
    tensionAssigningPoly G α = ∑ᶠ X : {X : Set E // X ∈ dualOrderCompatibleSubsets G},
      graphCompatDelta G α X.1 • (-1 : Polynomial ℤ) ^ X.1.ncard *
        (Polynomial.X - 1) ^ (graphRank G - (V(G).ncard - (G.restrict X.1).componentCount)) := by
  rw [tensionAssigningPoly_eq_assigningPoly,
    kochol_assigningPoly_linearOrdering_thm2 (IsHomogeneousAssigning.of_isAdmissible hα),
    ← finsum_comp_equiv (Equiv.subtypeEquivRight
      (mem_dualOrderCompatibleSubsets_iff_isDualOrderCompatible G)).symm]
  refine finsum_congr fun X ↦ ?_
  have hXE : X.1 ⊆ E(G) := G.cycleMatroid_ground ▸ X.2.subset_ground
  have h := G.cycleMatroid.contract_rk_add_rk_eq X.1 (E(G) \ X.1)
  have hcrk : (G.cycleMatroid ／ X.1).rk (E(G) \ X.1) = (G.cycleMatroid ／ X.1).rank := by
    rw [← rk_ground, contract_ground, G.cycleMatroid_ground]
  rw [sdiff_union_of_subset hXE, hcrk, ← G.cycleMatroid_ground, rk_ground,
    ← graphRank_eq_cycleMatroid_rank, cycleMatroid_restrict_rk_eq hXE] at h
  rw [Equiv.subtypeEquivRight_symm_apply_coe, graphCompatDelta_eq_compatIndicator,
    show (G.cycleMatroid ／ X.1).rank =
      graphRank G - (V(G).ncard - (G.restrict X.1).componentCount) by omega]

/-- **Corollary 3.6 (`\label{Other-Expression}`)**: repaired `P(G, α)` dual-order expansion. -/
theorem cycleAssigningPoly_eq_sum_dualOrderCompatible {G : Graph V E} [Finite V(G)] [Finite E(G)]
    [LinearOrder E] {α : Assigning G} (hα : IsAdmissible G α) :
    cycleAssigningPoly G α = Polynomial.X ^ G.componentCount *
      ∑ᶠ X : {X : Set E // X ∈ dualOrderCompatibleSubsets G},
        graphCompatDelta G α X.1 • (-1 : Polynomial ℤ) ^ X.1.ncard *
          (Polynomial.X - 1) ^ ((G.restrict X.1).componentCount - G.componentCount) := by
  rw [cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly,
    tensionAssigningPoly_eq_sum_dualOrderCompatible hα]
  simp_rw [← graphRank_sub_of_isSpanningSubgraph (G.restrict_isSpanningSubgraph _)]

/-- **Counterexample to the unshifted second formula of Corollary 3.6**: on the single-bridge
graph `G = Graph.banana false true {()}` with `α = 0`, `cycleAssigningPoly G α = X * (X - 1)`,
whereas the unshifted dual-order sum evaluates to `(X - 1)^2`. -/
theorem exists_counterexample_otherExpression_cycleAssigningPoly :
    let G : Graph Bool Unit := Graph.banana false true ({()} : Set Unit)
    let α : Assigning G := 0
    IsAdmissible G α ∧ cycleAssigningPoly G α = Polynomial.X * (Polynomial.X - 1) ∧
    (∑ᶠ X : {X : Set Unit // X ∈ dualOrderCompatibleSubsets G},
      graphCompatDelta G α X.1 • (-1 : Polynomial ℤ) ^ X.1.ncard *
        (Polynomial.X - 1) ^ (G.restrict X.1).componentCount) = (Polynomial.X - 1) ^ 2 ∧
    cycleAssigningPoly G α ≠
      ∑ᶠ X : {X : Set Unit // X ∈ dualOrderCompatibleSubsets G},
        graphCompatDelta G α X.1 • (-1 : Polynomial ℤ) ^ X.1.ncard *
          (Polynomial.X - 1) ^ (G.restrict X.1).componentCount := by
  let G : Graph Bool Unit := Graph.banana false true ({()} : Set Unit); let α : Assigning G := 0
  have hb : G.IsBridge () := isBridge_iff_exists_not_reachable_deleteEdges.mpr
    ⟨false, true, by simp [G], fun hr ↦ by
      obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr; cases p with | cons _ hf _ => simp [G] at hf⟩
  have hLHS : cycleAssigningPoly G α = Polynomial.X * (Polynomial.X - 1) := by
    have h := X_mul_cycleAssigningPoly_of_isBridge hb α
    rw [cycleAssigningPoly_of_edgeSet_eq_empty (by simp [G] : E(G.deleteEdges {()}) = ∅),
      show V(G.deleteEdges {()}) = {false, true} by simp [G], ncard_pair Bool.false_ne_true] at h
    exact mul_left_cancel₀ Polynomial.X_ne_zero (by rw [h]; ring)
  suffices hRHS : (∑ᶠ X : {X : Set Unit // X ∈ dualOrderCompatibleSubsets G},
      graphCompatDelta G α X.1 • (-1 : Polynomial ℤ) ^ X.1.ncard *
        (Polynomial.X - 1) ^ (G.restrict X.1).componentCount) = (Polynomial.X - 1) ^ 2 from
    ⟨IsAdmissible.zero, hLHS, hRHS, fun heq ↦ by
      have hev := congrArg (Polynomial.eval (0 : ℤ)) heq; rw [hLHS, hRHS] at hev; simp at hev⟩
  rw [finsum_eq_single _ ⟨∅, empty_subset _, fun _ m _ _ h ↦
      singleton_ne_empty m (h.symm.trans (empty_inter _))⟩ fun ⟨X, _, hc⟩ hne ↦ absurd
    (Subtype.ext <| eq_empty_of_forall_notMem fun u hu ↦ hc {()} ()
      (Graph.isBond_banana Bool.false_ne_true (singleton_nonempty ()))
      ⟨mem_singleton (), fun _ _ ↦ le_rfl⟩ (by ext z; simp [Subsingleton.elim z u ▸ hu])) hne,
    show (G.restrict (∅ : Set Unit)).componentCount = 2 from by
      rw [show G.restrict (∅ : Set Unit) = Graph.noEdge V(G) Unit from by ext <;> simp,
        componentCount_noEdge, show V(G) = {false, true} by simp [G],
        ncard_pair Bool.false_ne_true]]
  simp [(graphCompatDelta_eq_one_iff G α ∅).mpr fun _ _ ↦ rfl]

end Papers.arxiv_2409_12404
