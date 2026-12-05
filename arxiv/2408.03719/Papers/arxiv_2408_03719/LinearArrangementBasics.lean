module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Baoren Peng, Suijie Wang,
   Jinxing Yang, "Two Bijections on NBC Subsets", arXiv:2408.03719,
   https://arxiv.org/abs/2408.03719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03719.Defs
public import PaperLib.Combinatorics.OrientedMatroid.VectorMatroid
public import PaperLib.Geometry.HyperplaneArrangement.Zaslavsky
public import PaperLib.Optimization.IntegerProgramming.Motzkin

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear Hyperplane Arrangements, Circuits, and Region–Acyclic Bijection

Formalizes Section 3.1 and the Gordan/Motzkin region–acyclic bijection of
Fu–Peng–Wang–Yang (`arXiv:2408.03719`) for real linear multi-arrangements
`f : ι → Module.Dual ℝ V` indexed by a finite subset `s : Finset ι`:
- Linear hyperplanes, halfspaces, `subspaceOf`, `resFunctional`, `linearArrFinset`,
  `contractArrFinset`, `linearArrSM`, and `linearArrOM`.
- Dual annihilator `ker_res_eq_span`, geometric circuits `isLinearCircuit_iff_isCircuit`,
  and `isLinearNBC_iff` (`\eqref{two-NBC}`).
- Minor compatibility `linearArr_minor_circuits_eq` (`M(A \ S / T) = M(A) \ S / T`).
- Gordan/Motzkin alternative `exists_point_sign_iff_isAcyclic` and region–acyclic
  bijection `regionEquivAcyclic` (`\eqref{region-acyclic}`).
-/

public section

namespace Papers.arxiv_2408_03719

open Set HyperplaneArrangement

/-! ### 1. Linear Hyperplanes, Halfspaces, Oriented Matroids, and Geometric Circuits -/

section LinearArrangementDefs

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear hyperplane `{x : V | f e x = 0}` associated with index `e`. -/
def linHyperplane (f : ι → Module.Dual ℝ V) (e : ι) : Set V := {x | f e x = 0}
lemma linHyperplane_def (f : ι → Module.Dual ℝ V) (e : ι) :
    linHyperplane f e = {x | f e x = 0} := by rfl
@[simp] theorem mem_linHyperplane_iff {f : ι → Module.Dual ℝ V} {e : ι} {x : V} :
    x ∈ linHyperplane f e ↔ f e x = 0 := by rfl

/-- The open positive halfspace `{x : V | 0 < f e x}` associated with index `e`. -/
def linHalfspacePos (f : ι → Module.Dual ℝ V) (e : ι) : Set V := {x | 0 < f e x}
lemma linHalfspacePos_def (f : ι → Module.Dual ℝ V) (e : ι) :
    linHalfspacePos f e = {x | 0 < f e x} := by rfl
@[simp] theorem mem_linHalfspacePos_iff {f : ι → Module.Dual ℝ V} {e : ι} {x : V} :
    x ∈ linHalfspacePos f e ↔ 0 < f e x := by rfl

/-- The open negative halfspace `{x : V | f e x < 0}` associated with index `e`. -/
def linHalfspaceNeg (f : ι → Module.Dual ℝ V) (e : ι) : Set V := {x | f e x < 0}
lemma linHalfspaceNeg_def (f : ι → Module.Dual ℝ V) (e : ι) :
    linHalfspaceNeg f e = {x | f e x < 0} := by rfl
@[simp] theorem mem_linHalfspaceNeg_iff {f : ι → Module.Dual ℝ V} {e : ι} {x : V} :
    x ∈ linHalfspaceNeg f e ↔ f e x < 0 := by rfl

/-- Intersection subspace `⋂ e ∈ B, ker (f e)` for a subset of indices `B : Set ι`. -/
def subspaceOf (f : ι → Module.Dual ℝ V) (B : Set ι) : Submodule ℝ V :=
  ⨅ e ∈ B, LinearMap.ker (f e)
lemma subspaceOf_def (f : ι → Module.Dual ℝ V) (B : Set ι) :
    subspaceOf f B = ⨅ e ∈ B, LinearMap.ker (f e) := by rfl
@[simp] theorem mem_subspaceOf_iff {f : ι → Module.Dual ℝ V} {B : Set ι} {x : V} :
    x ∈ subspaceOf f B ↔ ∀ e ∈ B, f e x = 0 := by
  simp [subspaceOf, Submodule.mem_iInf, LinearMap.mem_ker]
@[simp] theorem subspaceOf_empty (f : ι → Module.Dual ℝ V) : subspaceOf f ∅ = ⊤ := by
  simp [subspaceOf]
theorem subspaceOf_mono {f : ι → Module.Dual ℝ V} {B₁ B₂ : Set ι} (h : B₁ ⊆ B₂) :
    subspaceOf f B₂ ≤ subspaceOf f B₁ := fun _ hx ↦
  mem_subspaceOf_iff.mpr fun e he ↦ mem_subspaceOf_iff.mp hx e (h he)
@[simp] theorem subspaceOf_insert (f : ι → Module.Dual ℝ V) (e : ι) (B : Set ι) :
    subspaceOf f (insert e B) = LinearMap.ker (f e) ⊓ subspaceOf f B := by ext x; simp

/-- Restriction of `f e` to the intersection subspace `↥(subspaceOf f B)`. -/
def resFunctional (f : ι → Module.Dual ℝ V) (B : Set ι) (e : ι) :
    Module.Dual ℝ ↥(subspaceOf f B) := (f e).comp (subspaceOf f B).subtype
lemma resFunctional_def (f : ι → Module.Dual ℝ V) (B : Set ι) (e : ι) :
    resFunctional f B e = (f e).comp (subspaceOf f B).subtype := by rfl
@[simp] theorem resFunctional_apply (f : ι → Module.Dual ℝ V) (B : Set ι) (e : ι)
    (x : ↥(subspaceOf f B)) : resFunctional f B e x = f e x.1 := by rfl

/-- The finite linear hyperplane arrangement in `V` induced by `(f, s)`. -/
noncomputable def linearArrFinset (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) : Finset (AffineHyperplane ℝ V) := by
  classical exact s.attach.image fun e ↦ AffineHyperplane.mkOfDual (hf e.1 e.2) 0
theorem mem_linearArrFinset_iff {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {hf : ∀ e ∈ s, f e ≠ 0} {H : AffineHyperplane ℝ V} :
    H ∈ linearArrFinset f s hf ↔
      ∃ (e : ι) (he : e ∈ s), AffineHyperplane.mkOfDual (hf e he) 0 = H := by
  classical simp [linearArrFinset]

/-- The contracted hyperplane arrangement `A_T / B` inside `↥(subspaceOf f B)`. -/
noncomputable def contractArrFinset (f : ι → Module.Dual ℝ V) (s : Finset ι) (T B : Set ι) :
    Finset (AffineHyperplane ℝ ↥(subspaceOf f B)) := by
  classical
  exact (s.filter fun e ↦ e ∈ T ∧ resFunctional f B e ≠ 0).attach.image fun e ↦
    AffineHyperplane.mkOfDual (Finset.mem_filter.mp e.2).2.2 0
theorem mem_contractArrFinset_iff {f : ι → Module.Dual ℝ V} {s : Finset ι} {T B : Set ι}
    {H : AffineHyperplane ℝ ↥(subspaceOf f B)} :
    H ∈ contractArrFinset f s T B ↔ ∃ e ∈ s, e ∈ T ∧
      ∃ hne : resFunctional f B e ≠ 0, AffineHyperplane.mkOfDual hne 0 = H := by
  classical
  simp only [contractArrFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  exact ⟨fun ⟨e, h, hEq⟩ ↦ ⟨e, h.1, h.2.1, h.2.2, hEq⟩,
    fun ⟨e, h1, h2, h3, hEq⟩ ↦ ⟨e, ⟨h1, h2, h3⟩, hEq⟩⟩

/-- The signed-circuit oriented matroid `M(A)` associated with linear family `(f, s)`. -/
noncomputable def linearArrSM (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    OrientedMatroid.SignedMatroid ι :=
  OrientedMatroid.vectorSignedMatroid ℝ f (s : Set ι) s.finite_toSet
lemma linearArrSM_def (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    linearArrSM f s =
      OrientedMatroid.vectorSignedMatroid ℝ f (s : Set ι) s.finite_toSet := by rfl
@[simp] theorem linearArrSM_ground (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    (linearArrSM f s).E = (s : Set ι) := by rfl
theorem linearArrSM_toMatroid_eq (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    (linearArrSM f s).toMatroid = Matroid.vectorMatroid ℝ f (s : Set ι) :=
  OrientedMatroid.vectorSignedMatroid_toMatroid_eq ℝ f (s : Set ι) s.finite_toSet

/-- The `Matroid.Orientation` associated with `linearArrSM f s`. -/
noncomputable def linearArrOM (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    (linearArrSM f s).toMatroid.Orientation := toMatroidOrientation (linearArrSM f s)
lemma linearArrOM_def (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    linearArrOM f s = toMatroidOrientation (linearArrSM f s) := by rfl
theorem linearArrOM_ground (f : ι → Module.Dual ℝ V) (s : Finset ι) :
    (linearArrSM f s).toMatroid.E = (s : Set ι) := by
  rw [linearArrSM_toMatroid_eq, Matroid.vectorMatroid_ground]

end LinearArrangementDefs

section LinearArrComplements

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mem_setAffineComplement_linearArrFinset_iff {f : ι → Module.Dual ℝ V}
    {s : Finset ι} {hf : ∀ e ∈ s, f e ≠ 0} {x : V} :
    x ∈ setAffineComplement (linearArrFinset f s hf) ↔ ∀ e ∈ s, f e x ≠ 0 := by
  rw [mem_setAffineComplement_iff]; refine ⟨fun h e he h0 ↦
    h _ (mem_linearArrFinset_iff.mpr ⟨e, he, rfl⟩)
      ((AffineHyperplane.mem_mkOfDual_iff (hf e he) 0).mpr h0), fun h H hH hxH ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_linearArrFinset_iff.mp hH
  exact h e he ((AffineHyperplane.mem_mkOfDual_iff (hf e he) 0).mp hxH)

theorem mem_setAffineComplement_contractArrFinset_iff {f : ι → Module.Dual ℝ V}
    {s : Finset ι} {T B : Set ι} {x : ↥(subspaceOf f B)} :
    x ∈ setAffineComplement (contractArrFinset f s T B) ↔
      ∀ e ∈ s, e ∈ T → resFunctional f B e ≠ 0 → f e x.1 ≠ 0 := by
  rw [mem_setAffineComplement_iff]; refine ⟨fun h e hes heT hne h0 ↦
    h _ (mem_contractArrFinset_iff.mpr ⟨e, hes, heT, hne, rfl⟩)
      ((AffineHyperplane.mem_mkOfDual_iff hne 0).mpr h0), fun h H hH hxH ↦ ?_⟩
  obtain ⟨e, hes, heT, hne, rfl⟩ := mem_contractArrFinset_iff.mp hH
  exact h e hes heT hne ((AffineHyperplane.mem_mkOfDual_iff hne 0).mp hxH)

end LinearArrComplements

section DualAndCircuits

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

private lemma dualCoannihilator_span_eq_subspaceOf (f : ι → Module.Dual ℝ V) (T : Set ι) :
    (Submodule.span ℝ (f '' T)).dualCoannihilator = subspaceOf f T := by
  ext x; rw [Submodule.mem_dualCoannihilator, mem_subspaceOf_iff]
  refine ⟨fun h e he ↦ h (f e) (Submodule.subset_span ⟨e, he, rfl⟩), fun h φ hφ ↦ ?_⟩
  induction hφ using Submodule.span_induction with
  | mem _ hm => obtain ⟨e, he, rfl⟩ := hm; exact h e he
  | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ hφ => simp [hφ]

/-- Geometric circuit predicate: `B ⊆ s` is a minimal nonempty subset satisfying
`dim(⋂ B) + |B| = dim V + 1`. -/
def IsLinearCircuit (f : ι → Module.Dual ℝ V) (s : Finset ι) (B : Set ι) : Prop :=
  B ⊆ (s : Set ι) ∧ B.Nonempty ∧
    Module.finrank ℝ ↥(subspaceOf f B) + B.ncard = Module.finrank ℝ V + 1 ∧
    ∀ B' ⊂ B, B'.Nonempty →
      Module.finrank ℝ ↥(subspaceOf f B') + B'.ncard ≠ Module.finrank ℝ V + 1
lemma isLinearCircuit_def (f : ι → Module.Dual ℝ V) (s : Finset ι) (B : Set ι) :
    IsLinearCircuit f s B ↔ B ⊆ (s : Set ι) ∧ B.Nonempty ∧
      Module.finrank ℝ ↥(subspaceOf f B) + B.ncard = Module.finrank ℝ V + 1 ∧
      ∀ B' ⊂ B, B'.Nonempty →
        Module.finrank ℝ ↥(subspaceOf f B') + B'.ncard ≠ Module.finrank ℝ V + 1 := by rfl

private lemma linearIndepOn_iff_finrank_span_eq (f : ι → Module.Dual ℝ V) {B : Set ι}
    (hB : B.Finite) :
    LinearIndepOn ℝ f B ↔ Module.finrank ℝ ↥(Submodule.span ℝ (f '' B)) = B.ncard := by
  have : Fintype B := hB.fintype; let φ := Fintype.linearCombination ℝ (fun x : B ↦ f x.1)
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [Fintype.range_linearCombination, ← Set.image_eq_range, Module.finrank_pi ℝ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hrk
  change LinearIndependent ℝ (fun x : B ↦ f x.1) ↔ _; rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli ↦ ?_, fun heq c hc ↦ ?_⟩
  · have hker : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.mpr fun u v huv ↦ funext fun x ↦
      sub_eq_zero.mp (hli (u - v) (by change φ (u - v) = 0; rw [map_sub, huv, sub_self]) x)
    rwa [hker, finrank_bot, add_zero] at hrk
  · rw [heq, Nat.add_eq_left, Submodule.finrank_eq_zero] at hrk
    exact fun x ↦ congrFun ((Submodule.mem_bot ℝ).mp (hrk ▸ (hc : c ∈ LinearMap.ker φ))) x

section FiniteDimCircuits

variable [FiniteDimensional ℝ V]

/-- Dual annihilator kernel formula: `ker (res : Dual ℝ V →ₗ[ℝ] Dual ℝ ↥(subspaceOf f T))`
equals `span ℝ (f '' T)`. -/
theorem ker_res_eq_span (f : ι → Module.Dual ℝ V) (T : Set ι) :
    LinearMap.ker (subspaceOf f T).subtype.dualMap = Submodule.span ℝ (f '' T) := by
  refine le_antisymm (fun φ hφ ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hφ
    have hle : (⨅ e : T, LinearMap.ker (f e.1)) ≤ LinearMap.ker φ := fun x hx ↦ by
      rw [Submodule.mem_iInf] at hx; simpa [LinearMap.dualMap_apply] using DFunLike.congr_fun hφ
        ⟨x, mem_subspaceOf_iff.mpr fun e he ↦ LinearMap.mem_ker.mp (hx ⟨e, he⟩)⟩
    simpa [Set.image_eq_range] using FiniteDimensional.mem_span_of_iInf_ker_le_ker hle
  · rw [Submodule.span_le]; rintro _ ⟨e, heT, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; ext ⟨x, hx⟩; exact mem_subspaceOf_iff.mp hx e heT

theorem finrank_span_add_finrank_subspaceOf (f : ι → Module.Dual ℝ V) (T : Set ι) :
    Module.finrank ℝ ↥(Submodule.span ℝ (f '' T)) + Module.finrank ℝ ↥(subspaceOf f T) =
      Module.finrank ℝ V := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (f '' T))
  rwa [dualCoannihilator_span_eq_subspaceOf] at h

theorem resFunctional_eq_zero_iff_mem_span (f : ι → Module.Dual ℝ V) (T : Set ι) (e : ι) :
    resFunctional f T e = 0 ↔ f e ∈ Submodule.span ℝ (f '' T) := by
  rw [← ker_res_eq_span f T, LinearMap.mem_ker]; rfl

private lemma finrank_subspaceOf_add_ncard_of_isCircuit (f : ι → Module.Dual ℝ V)
    {s : Finset ι} {C : Set ι} (hC : (Matroid.vectorMatroid ℝ f (s : Set ι)).IsCircuit C) :
    Module.finrank ℝ ↥(subspaceOf f C) + C.ncard = Module.finrank ℝ V + 1 := by
  obtain ⟨e, heC⟩ := hC.nonempty; have hCfin : C.Finite := s.finite_toSet.subset hC.subset_ground
  have hind : LinearIndepOn ℝ f (C \ {e}) := (hC.sdiff_singleton_indep heC).2
  have hmem_span : f e ∈ Submodule.span ℝ (f '' (C \ {e})) := by_contra fun hnot ↦ by
    have hli := (linearIndepOn_insert (s := C \ {e}) (a := e) fun h ↦ h.2 rfl).mpr ⟨hind, hnot⟩
    rw [insert_sdiff_singleton, insert_eq_of_mem heC] at hli
    exact hC.not_indep ⟨hC.subset_ground, hli⟩
  have hspan_eq : Submodule.span ℝ (f '' C) = Submodule.span ℝ (f '' (C \ {e})) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.image_mono sdiff_subset))
    rintro _ ⟨x, hxC, rfl⟩; rcases eq_or_ne x e with rfl | hne
    exacts [hmem_span, Submodule.subset_span ⟨x, ⟨hxC, hne⟩, rfl⟩]
  have hr_eq : Module.finrank ℝ ↥(Submodule.span ℝ (f '' C)) = (C \ {e}).ncard := by
    rw [hspan_eq, ← linearIndepOn_iff_finrank_span_eq f hCfin.sdiff]; exact hind
  have hcard : C.ncard = (C \ {e}).ncard + 1 := (Set.ncard_sdiff_singleton_add_one heC hCfin).symm
  have hsum := finrank_span_add_finrank_subspaceOf f C; omega

/-- Equivalence between geometric circuits and circuits of `Matroid.vectorMatroid ℝ f s`. -/
theorem isLinearCircuit_iff_isCircuit (f : ι → Module.Dual ℝ V) (s : Finset ι) (B : Set ι) :
    IsLinearCircuit f s B ↔ (Matroid.vectorMatroid ℝ f (s : Set ι)).IsCircuit B := by
  rw [isLinearCircuit_def]; constructor
  · rintro ⟨hBs, _, hdim, hmin⟩
    have hnot : ¬ (Matroid.vectorMatroid ℝ f (s : Set ι)).Indep B := fun hind ↦ by
      have hr := (linearIndepOn_iff_finrank_span_eq f (s.finite_toSet.subset hBs)).mp
        ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp hind).2
      have hsum := finrank_span_add_finrank_subspaceOf f B; omega
    have hdep : (Matroid.vectorMatroid ℝ f (s : Set ι)).Dep B :=
      ⟨hnot, by rwa [Matroid.vectorMatroid_ground]⟩
    obtain ⟨C, hCB, hC⟩ := hdep.exists_isCircuit_subset
    rcases eq_or_ssubset_of_subset hCB with rfl | hssub
    exacts [hC, (hmin C hssub hC.nonempty (finrank_subspaceOf_add_ncard_of_isCircuit f hC)).elim]
  · refine fun hB ↦ ⟨hB.subset_ground, hB.nonempty,
      finrank_subspaceOf_add_ncard_of_isCircuit f hB, fun B' hB' _ hdim ↦ ?_⟩
    have hr := (linearIndepOn_iff_finrank_span_eq f
      ((s.finite_toSet.subset hB.subset_ground).subset hB'.subset)).mp
      ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp (hB.ssubset_indep hB')).2
    have hsum := finrank_span_add_finrank_subspaceOf f B'; omega

end FiniteDimCircuits

section OrderedLinearNBC

variable [LinearOrder ι]

/-- Broken circuit of the linear arrangement `(f, s)`. -/
def IsLinearBrokenCircuit (f : ι → Module.Dual ℝ V) (s : Finset ι) (B : Set ι) : Prop :=
  ∃ C e, IsLinearCircuit f s C ∧ IsGreatest C e ∧ B = C \ {e}
lemma isLinearBrokenCircuit_def (f : ι → Module.Dual ℝ V) (s : Finset ι) (B : Set ι) :
    IsLinearBrokenCircuit f s B ↔
      ∃ C e, IsLinearCircuit f s C ∧ IsGreatest C e ∧ B = C \ {e} := by rfl
theorem isLinearBrokenCircuit_iff [FiniteDimensional ℝ V] (f : ι → Module.Dual ℝ V)
    (s : Finset ι) (B : Set ι) :
    IsLinearBrokenCircuit f s B ↔ IsBrokenCircuitMax (Matroid.vectorMatroid ℝ f (s : Set ι)) B := by
  simp only [isLinearBrokenCircuit_def, isBrokenCircuitMax_def, isLinearCircuit_iff_isCircuit]

/-- NBC subset of the linear arrangement `(f, s)`. -/
def IsLinearNBC (f : ι → Module.Dual ℝ V) (s : Finset ι) (I : Set ι) : Prop :=
  I ⊆ (s : Set ι) ∧ ∀ ⦃B : Set ι⦄, IsLinearBrokenCircuit f s B → ¬ B ⊆ I
lemma isLinearNBC_def (f : ι → Module.Dual ℝ V) (s : Finset ι) (I : Set ι) :
    IsLinearNBC f s I ↔
      I ⊆ (s : Set ι) ∧ ∀ ⦃B : Set ι⦄, IsLinearBrokenCircuit f s B → ¬ B ⊆ I := by rfl

/-- `\eqref{two-NBC}`: `I` is an NBC subset of the linear arrangement iff it is an NBC subset of
`Matroid.vectorMatroid ℝ f s`. -/
theorem isLinearNBC_iff [FiniteDimensional ℝ V] (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (I : Set ι) :
    IsLinearNBC f s I ↔ IsNBCMax (Matroid.vectorMatroid ℝ f (s : Set ι)) I := by
  simp only [isLinearNBC_def, isNBCMax_def, Matroid.vectorMatroid_ground,
    isLinearBrokenCircuit_iff]

end OrderedLinearNBC

end DualAndCircuits

/-! ### 2. Minor Compatibility and Gordan/Motzkin Region-Acyclic Bijection -/

section MinorAndMotzkin

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

private lemma mem_linearArrOM_circuits_iff (f : ι → Module.Dual ℝ V) (s : Finset ι)
    {C : Matroid.SignedSet ι} :
    C ∈ (linearArrOM f s).circuits ↔
      C.supp ⊆ (s : Set ι) ∧ (Matroid.vectorMatroid ℝ f (s : Set ι)).IsCircuit C.supp ∧
      ∃ c : ι → ℝ, (∀ x ∈ C.pos, 0 < c x) ∧ (∀ x ∈ C.neg, c x < 0) ∧
        (∀ x ∉ C.supp, c x = 0) ∧ ∑ᶠ x, c x • f x = 0 := by
  rw [linearArrOM_def, mem_toMatroidOrientation_circuits_iff, linearArrSM_def,
    OrientedMatroid.vectorSignedMatroid_isCircuit_iff, OrientedMatroid.isVectorSignedCircuit_iff,
    toOrientedSignedSet_support, toOrientedSignedSet_pos, toOrientedSignedSet_neg]

variable [FiniteDimensional ℝ V]

/-- Minor compatibility at the underlying vector matroid level. -/
theorem linearArr_minor_matroid_eq (f : ι → Module.Dual ℝ V) (s : Finset ι)
    {S T : Set ι} (hdisj : Disjoint S T) (hTs : T ⊆ (s : Set ι)) :
    (((linearArrSM f s).toMatroid.delete S).contract T) =
      Matroid.vectorMatroid ℝ (resFunctional f T) ((s : Set ι) \ (S ∪ T)) := by
  rw [linearArrSM_toMatroid_eq, Matroid.vectorMatroid_delete, Matroid.vectorMatroid_contract,
    show T ∩ ((s : Set ι) \ S) = T from Set.inter_eq_left.mpr fun _ h ↦
      ⟨hTs h, fun hxS ↦ Set.disjoint_left.mp hdisj hxS h⟩,
    show ((s : Set ι) \ S) \ T = (s : Set ι) \ (S ∪ T) by
      ext x; simp [mem_sdiff, mem_union, not_or, and_assoc]]
  let res := (subspaceOf f T).subtype.dualMap
  let eQuot := Submodule.quotEquivOfEq (Submodule.span ℝ (f '' T)) (LinearMap.ker res)
    (ker_res_eq_span f T).symm
  let g := (LinearMap.range res).subtype.comp
    (res.quotKerEquivRange.toLinearMap.comp eQuot.toLinearMap)
  have hg_inj : Function.Injective g :=
    (Submodule.injective_subtype _).comp (res.quotKerEquivRange.injective.comp eQuot.injective)
  rw [← show g ∘ (Submodule.mkQ (Submodule.span ℝ (f '' T)) ∘ f) = resFunctional f T from rfl]
  exact (Matroid.vectorMatroid_comp_of_injective g hg_inj
    (Submodule.mkQ (Submodule.span ℝ (f '' T)) ∘ f) ((s : Set ι) \ (S ∪ T))).symm

private lemma finsum_resFunctional_eq_zero {f : ι → Module.Dual ℝ V} {T : Set ι}
    [DecidablePred (· ∈ T)] {c : ι → ℝ} (hc_fin : (Function.support c).Finite)
    (hsum : ∑ᶠ x, c x • f x = 0) :
    ∑ᶠ x, (if x ∈ T then 0 else c x) • resFunctional f T x = 0 := by
  classical
  let res := (subspaceOf f T).subtype.dualMap
  have hsub1 : Function.support (fun x ↦ c x • f x) ⊆ (hc_fin.toFinset : Set ι) :=
    (Function.support_smul_subset_left c f).trans hc_fin.coe_toFinset.ge
  have hsub2 : Function.support (fun x ↦ c x • resFunctional f T x) ⊆
      (hc_fin.toFinset : Set ι) :=
    (Function.support_smul_subset_left c (resFunctional f T)).trans hc_fin.coe_toFinset.ge
  have hres_sum : ∑ᶠ x, c x • resFunctional f T x = 0 := by
    have hmap : res (∑ x ∈ hc_fin.toFinset, c x • f x) = 0 := by
      rw [← finsum_eq_sum_of_support_subset _ hsub1, hsum, map_zero]
    rw [map_sum] at hmap; rw [finsum_eq_sum_of_support_subset _ hsub2]
    simpa only [map_smul, show ∀ x, res (f x) = resFunctional f T x from fun _ ↦ rfl] using hmap
  have hsupp : Function.support (fun x ↦ (if x ∈ T then 0 else c x) • resFunctional f T x) ⊆
      (hc_fin.toFinset : Set ι) := fun x hx ↦ hc_fin.mem_toFinset.mpr fun hc0 ↦
    Function.mem_support.mp hx (by split_ifs <;> simp [hc0])
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← hres_sum,
    finsum_eq_sum_of_support_subset _ hsub2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs with hxT
  exacts [by simp [(resFunctional_eq_zero_iff_mem_span f T x).mpr
    (Submodule.subset_span ⟨x, hxT, rfl⟩)], rfl]

/-- **Minor Compatibility**: for disjoint `S, T ⊆ s`, `M(A) \ S / T` has the exact same signed
circuits as `M(A \ S / T)`. -/
theorem linearArr_minor_circuits_eq (f : ι → Module.Dual ℝ V) (s t : Finset ι)
    {S T : Set ι} (hdisj : Disjoint S T) (hTs : T ⊆ (s : Set ι))
    (ht : (t : Set ι) = (s : Set ι) \ (S ∪ T)) :
    (((linearArrOM f s).delete S).contract T).circuits =
      (linearArrOM (resFunctional f T) t).circuits := by
  classical
  have hm_eq : (((linearArrSM f s).toMatroid.delete S).contract T) =
      (linearArrSM (resFunctional f T) t).toMatroid := by
    rw [linearArr_minor_matroid_eq f s hdisj hTs, linearArrSM_toMatroid_eq, ht]
  have hsub : (((linearArrOM f s).delete S).contract T).circuits ⊆
      (linearArrOM (resFunctional f T) t).circuits := by
    rintro C' hC'; rw [Matroid.Orientation.mem_contract_circuits_iff] at hC'
    obtain ⟨_, C, hC, rfl⟩ := hC'; rw [Matroid.Orientation.mem_delete_circuits_iff] at hC
    obtain ⟨hCO, hC_disj⟩ := hC; rw [mem_linearArrOM_circuits_iff] at hCO ⊢
    obtain ⟨hCs, _, c, hc_pos, hc_neg, hc_zero, hc_sum⟩ := hCO
    have hc_fin : (Function.support c).Finite := (s.finite_toSet.subset hCs).subset fun x hx ↦
      by_contra fun hnot ↦ Function.mem_support.mp hx (hc_zero x hnot)
    refine ⟨by rw [Matroid.SignedSet.supp_sdiff, ht]; exact fun x ⟨hxC, hxT⟩ ↦
        ⟨hCs hxC, fun h ↦ h.elim (Set.disjoint_left.mp hC_disj hxC) hxT⟩,
      by rwa [← linearArrSM_toMatroid_eq, ← hm_eq], fun x ↦ if x ∈ T then 0 else c x, ?_, ?_, ?_,
      finsum_resFunctional_eq_zero hc_fin hc_sum⟩
    · intro x hx; rw [Matroid.SignedSet.sdiff_pos] at hx
      simp only [hx.2, ↓reduceIte]; exact hc_pos x hx.1
    · intro x hx; rw [Matroid.SignedSet.sdiff_neg_set] at hx
      simp only [hx.2, ↓reduceIte]; exact hc_neg x hx.1
    · intro x hx; rw [Matroid.SignedSet.supp_sdiff] at hx; dsimp only
      split_ifs with hxT; exacts [rfl, hc_zero x fun h ↦ hx ⟨h, hxT⟩]
  ext C'; refine ⟨fun h ↦ hsub h, fun h ↦ ?_⟩
  have hC'c : (((linearArrSM f s).toMatroid.delete S).contract T).IsCircuit C'.supp := by
    rw [hm_eq]; exact (linearArrOM (resFunctional f T) t).isCircuit_of_mem h
  obtain ⟨C₁, hC₁, hsupp⟩ := ((linearArrOM f s).delete S).contract T |>.exists_mem_circuits hC'c
  rcases (linearArrOM (resFunctional f T) t).eq_or_eq_neg_of_supp_eq (hsub hC₁) h hsupp with
    rfl | rfl
  exacts [hC₁, ((linearArrOM f s).delete S).contract T |>.neg_mem hC₁]

omit [FiniteDimensional ℝ V] in
private lemma positive_circuit_of_nonneg_dep_aux
    (f : ι → Module.Dual ℝ V) (s : Finset ι) (A : Set ι) [DecidablePred (· ∈ A)] :
    ∀ (n : ℕ) (d : ι → ℝ), (∀ e, 0 ≤ d e) → Function.support d ⊆ (s : Set ι) →
      (Function.support d).ncard = n → (Function.support d).Nonempty →
      (∑ e ∈ s, d e • (if e ∈ A then f e else -f e) = 0) →
      ¬ IsAcyclic ((linearArrOM f s).reorient A) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd_nonneg hd_sub hncard hd_ne hd_sum hacyc
    let T := Function.support d
    let a : ι → Module.Dual ℝ V := fun e ↦ if e ∈ A then f e else -f e
    let c : ι → ℝ := fun e ↦ if e ∈ A then -d e else d e
    have hc_supp : Function.support c = T := by
      ext e; simp only [c, T, Function.mem_support, ne_eq]; split_ifs <;> simp
    have hsub_c : Function.support (fun e ↦ c e • f e) ⊆ (s : Set ι) :=
      (Function.support_smul_subset_left c f).trans fun _ hx ↦ hd_sub (hc_supp.subset hx)
    have hcsum : ∑ᶠ e, c e • f e = 0 := by
      rw [finsum_eq_sum_of_support_subset _ hsub_c, Finset.sum_congr rfl fun e _ ↦
          show c e • f e = -(d e • a e) from by ext v; dsimp [c, a]; split_ifs <;> simp,
        Finset.sum_neg_distrib, show ∑ e ∈ s, d e • a e = 0 from hd_sum, neg_zero]
    by_cases hcirc : (Matroid.vectorMatroid ℝ f (s : Set ι)).IsCircuit T
    · let C : Matroid.SignedSet ι := ⟨T \ A, T ∩ A, Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2⟩
      have hC_supp : C.supp = T := by ext e; change e ∈ T \ A ∪ T ∩ A ↔ e ∈ T; simp
      have hCO : C ∈ (linearArrOM f s).circuits := by
        rw [mem_linearArrOM_circuits_iff]
        refine ⟨hC_supp ▸ hd_sub, hC_supp ▸ hcirc, c, ?_, ?_, ?_, hcsum⟩
        · rintro e ⟨heT, heA⟩; simp only [c, heA, ↓reduceIte]
          exact lt_of_le_of_ne (hd_nonneg e) (Ne.symm (Function.mem_support.mp heT))
        · rintro e ⟨heT, heA⟩; simp only [c, heA, ↓reduceIte, neg_lt_zero]
          exact lt_of_le_of_ne (hd_nonneg e) (Ne.symm (Function.mem_support.mp heT))
        · intro e heC; rw [hC_supp, ← hc_supp] at heC; exact Function.notMem_support.mp heC
      exact (isAcyclic_def _).mp hacyc (C.reorient A)
        ((Matroid.Orientation.mem_reorient_circuits_iff).mpr <| by
          simpa [Matroid.SignedSet.reorient_reorient] using hCO)
        (by change ((C.neg \ A) ∪ (C.pos ∩ A)) = ∅; ext e; simp [C])
    · classical
      have hnot_indep : ¬ (Matroid.vectorMatroid ℝ f (s : Set ι)).Indep T := fun hind ↦ by
        obtain ⟨z, hz⟩ := hd_ne
        have hsum_t' : ∑ e ∈ s.filter (· ∈ T), c e • f e = 0 := by
          rw [← show ∑ e ∈ s, c e • f e = 0 by
            rwa [← finsum_eq_sum_of_support_subset (fun e ↦ c e • f e) hsub_c]]
          exact Finset.sum_subset (Finset.filter_subset _ _) fun x hxs hxt' ↦ by
            simp [Function.notMem_support.mp
              (hc_supp ▸ fun h ↦ hxt' (Finset.mem_filter.mpr ⟨hxs, h⟩))]
        exact Function.mem_support.mp (hc_supp ▸ hz) (linearIndepOn_iff'.mp
          ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp hind).2 (s.filter (· ∈ T)) c
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hsum_t' z
          (Finset.mem_filter.mpr ⟨hd_sub hz, hz⟩))
      rw [Matroid.isCircuit_iff_minimal_not_indep hd_sub] at hcirc
      obtain ⟨D, hD_dep, hD_ssub⟩ : ∃ D : Set ι,
          ¬ (Matroid.vectorMatroid ℝ f (s : Set ι)).Indep D ∧ D ⊂ T := by
        by_contra hno; push Not at hno; exact hcirc ⟨hnot_indep, fun D hD hDT ↦
          by_contra fun hns ↦ hno D hD (hDT.ssubset_of_not_subset hns)⟩
      have hnot_li_D : ¬ LinearIndepOn ℝ f D :=
        fun hli ↦ hD_dep ⟨hD_ssub.subset.trans hd_sub, hli⟩
      rw [linearIndepOn_iff'] at hnot_li_D; push Not at hnot_li_D
      obtain ⟨t, g₀, htD, hg₀_sum, e₀, he₀t, he₀_ne⟩ := hnot_li_D
      let g₁ : ι → ℝ := fun e ↦ if e ∈ A then g₀ e else -g₀ e
      let sgn : ℝ := if 0 < g₁ e₀ then 1 else -1
      let g : ι → ℝ := fun e ↦ if e ∈ t then sgn * g₁ e else 0
      have hg_supp : Function.support g ⊆ D := fun e he ↦ by_contra fun heD ↦
        Function.mem_support.mp he
          (by dsimp [g]; split_ifs with het; exacts [(heD (htD het)).elim, rfl])
      have hg_pos_e₀ : 0 < g e₀ := by
        have hg₁_e₀ : g₁ e₀ ≠ 0 := by dsimp [g₁]; split_ifs <;> simp [he₀_ne]
        dsimp [g, sgn]; simp only [he₀t, ↓reduceIte]; split_ifs with hp
        exacts [by simpa using hp,
          by rw [neg_one_mul, neg_pos]; exact lt_of_le_of_ne (not_lt.mp hp) hg₁_e₀]
      have hg_sum : ∑ e ∈ s, g e • a e = 0 := by
        rw [← Finset.sum_subset (fun e het ↦ hd_sub (hD_ssub.subset (htD het)))
            (fun e _ het ↦ by simp [g, het]),
          Finset.sum_congr rfl fun e het ↦ show g e • a e = sgn • (g₀ e • f e) from by
            ext v; dsimp [g, g₁, a]; simp only [het, ↓reduceIte]; split_ifs <;> simp [mul_assoc],
          ← Finset.smul_sum, hg₀_sum, smul_zero]
      obtain ⟨e_min, he_min_mem, he_min_le⟩ := (s.filter fun e ↦ 0 < g e).exists_min_image
        (fun e ↦ d e / g e) ⟨e₀, Finset.mem_filter.mpr
          ⟨hd_sub (hD_ssub.subset (htD he₀t)), hg_pos_e₀⟩⟩
      let μ := d e_min / g e_min
      have hge_min_pos : 0 < g e_min := (Finset.mem_filter.mp he_min_mem).2
      have hμ_pos : 0 < μ := div_pos (lt_of_le_of_ne (hd_nonneg e_min) (Ne.symm
        (Function.mem_support.mp (hD_ssub.subset (hg_supp (Function.mem_support.mpr
          hge_min_pos.ne')))))) hge_min_pos
      let d' : ι → ℝ := fun e ↦ d e - μ * g e
      have hd'_nonneg : ∀ e, 0 ≤ d' e := fun e ↦ by
        dsimp [d']; by_cases hgp : 0 < g e
        · have hes := hd_sub (hD_ssub.subset (hg_supp (Function.mem_support.mpr hgp.ne')))
          have := (le_div_iff₀ hgp).mp (he_min_le e (Finset.mem_filter.mpr ⟨hes, hgp⟩)); linarith
        · linarith [hd_nonneg e, mul_nonpos_of_nonneg_of_nonpos hμ_pos.le (not_lt.mp hgp)]
      have hd'_supp_sub : Function.support d' ⊆ T := fun e he ↦ by_contra fun heT ↦
        Function.mem_support.mp he (by simp [d', Function.notMem_support.mp heT,
          Function.notMem_support.mp fun h ↦ heT (hD_ssub.subset (hg_supp h))])
      have hd'_ssub : Function.support d' ⊂ T := ssubset_iff_subset_ne.mpr ⟨hd'_supp_sub,
        fun heq ↦ Function.mem_support.mp
          (heq ▸ hD_ssub.subset (hg_supp (Function.mem_support.mpr hge_min_pos.ne')))
          (by dsimp [d', μ]; rw [div_mul_cancel₀ _ hge_min_pos.ne', sub_self])⟩
      obtain ⟨z, hzT, hzD⟩ := exists_of_ssubset hD_ssub
      have hd'_ne : (Function.support d').Nonempty := ⟨z, Function.mem_support.mpr (by
        simp [d', Function.notMem_support.mp fun h ↦ hzD (hg_supp h),
          Function.mem_support.mp hzT])⟩
      have hd'_sum : ∑ e ∈ s, d' e • a e = 0 := by
        rw [Finset.sum_congr rfl fun e _ ↦ show d' e • a e = d e • a e - μ • (g e • a e) from
          by ext v; simp [d', sub_mul, mul_assoc], Finset.sum_sub_distrib, ← Finset.smul_sum,
          hd_sum, hg_sum, smul_zero, sub_zero]
      exact ih (Function.support d').ncard
        (hncard ▸ Set.ncard_lt_ncard hd'_ssub (s.finite_toSet.subset hd_sub))
        d' hd'_nonneg (hd'_supp_sub.trans hd_sub) rfl hd'_ne hd'_sum hacyc

/-- Gordan/Motzkin alternative: existence of a point realizing sign vector `A` on `s` is
equivalent to acyclicity of `(linearArrOM f s).reorient A`. -/
theorem exists_point_sign_iff_isAcyclic (f : ι → Module.Dual ℝ V) (s : Finset ι) (A : Set ι)
    [DecidablePred (· ∈ A)] :
    (∃ x : V, ∀ e ∈ s, if e ∈ A then f e x < 0 else 0 < f e x) ↔
      IsAcyclic ((linearArrOM f s).reorient A) := by
  let a : ↥s → Module.Dual ℝ V := fun e ↦ if e.1 ∈ A then f e.1 else -f e.1
  let b : Empty → Module.Dual ℝ V := Empty.elim
  have hlhs : (∃ x : V, ∀ e ∈ s, if e ∈ A then f e x < 0 else 0 < f e x) ↔
      ∃ φ : Module.Dual ℝ (Module.Dual ℝ V),
        (∀ i : ↥s, φ (a i) < 0) ∧ (∀ j : Empty, φ (b j) ≤ 0) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨Module.evalEquiv ℝ V x, fun i ↦ ?_, fun j ↦ j.elim⟩,
      fun ⟨φ, hφ, _⟩ ↦ ⟨(Module.evalEquiv ℝ V).symm φ, fun e hes ↦ ?_⟩⟩
    · have hxi := hx i.1 i.2; by_cases hiA : i.1 ∈ A <;>
        simp only [a, hiA, ↓reduceIte, map_neg, Module.evalEquiv_apply, neg_lt_zero] at hxi ⊢ <;>
        exact hxi
    · have hφi := hφ ⟨e, hes⟩; rw [← Module.apply_evalEquiv_symm_apply ℝ V (a ⟨e, hes⟩) φ] at hφi
      by_cases heA : e ∈ A <;>
        simp only [a, heA, ↓reduceIte, LinearMap.neg_apply, neg_lt_zero] at hφi ⊢ <;> exact hφi
  rw [hlhs, Module.Dual.exists_forall_lt_zero_and_le_zero_iff (K := ℝ) (V := Module.Dual ℝ V) a b]
  constructor
  · intro hall; rw [isAcyclic_def]; intro C' hC' hC'_pos
    rw [Matroid.Orientation.mem_reorient_circuits_iff] at hC'
    let C := C'.reorient A; have hCO := hC'; rw [mem_linearArrOM_circuits_iff] at hCO
    obtain ⟨hCs, _, c, hc_pos, hc_neg, hc_zero, hc_sum⟩ := hCO
    have hC'_neg : C'.neg = ∅ := hC'_pos
    have hC_pos_eq : C.pos = C'.pos \ A := by simp [C, Matroid.SignedSet.reorient_pos, hC'_neg]
    have hC_neg_eq : C.neg = C'.pos ∩ A := by
      simp [C, Matroid.SignedSet.reorient_neg_set, hC'_neg]
    have hC_supp_eq : C.supp = C'.pos := by
      ext e; change e ∈ C.pos ∪ C.neg ↔ e ∈ C'.pos; rw [hC_pos_eq, hC_neg_eq]; simp
    let y : ↥s → ℝ := fun e ↦ if e.1 ∈ A then -c e.1 else c e.1
    have hy_nonneg : 0 ≤ y := fun e ↦ by
      dsimp [y]; by_cases hs : e.1 ∈ C'.pos
      · split_ifs with heA
        exacts [neg_nonneg.mpr (hc_neg e.1 (hC_neg_eq ▸ ⟨hs, heA⟩)).le,
          (hc_pos e.1 (hC_pos_eq ▸ ⟨hs, heA⟩)).le]
      · rw [hc_zero e.1 (hC_supp_eq ▸ hs)]; split_ifs <;> norm_num
    have hy_sum : (∑ i : ↥s, y i • a i) + (∑ j : Empty, (0 : ℝ) • b j) = 0 := by
      rw [show (∑ j : Empty, (0 : ℝ) • b j) = 0 from Fintype.sum_empty _, add_zero]
      simp_rw [show ∀ e : ↥s, y e • a e = -(c e.1 • f e.1) from fun e ↦ by
        ext v; dsimp [y, a]; split_ifs <;> simp]
      rw [Finset.sum_coe_sort s (fun e ↦ -(c e • f e)), Finset.sum_neg_distrib]
      have hsub_s : Function.support (fun e ↦ c e • f e) ⊆ (s : Set ι) :=
        (Function.support_smul_subset_left c f).trans fun x hx ↦
          by_contra fun hnot ↦ Function.mem_support.mp hx (hc_zero x fun hxC ↦ hnot (hCs hxC))
      rw [← finsum_eq_sum_of_support_subset _ hsub_s, hc_sum, neg_zero]
    have hy0 := hall y 0 hy_nonneg le_rfl hy_sum
    obtain ⟨e₀, he₀⟩ := ((linearArrOM f s).reorient A).isCircuit_of_mem
      ((Matroid.Orientation.mem_reorient_circuits_iff).mpr hC') |>.nonempty
    have he₀_pos : e₀ ∈ C'.pos := he₀.resolve_right (by simp [hC'_neg])
    have hy_e₀ : y ⟨e₀, hCs (hC_supp_eq ▸ he₀_pos)⟩ = 0 := congrFun hy0 _
    dsimp [y] at hy_e₀; split_ifs at hy_e₀ with he₀A
    exacts [(hc_neg e₀ (hC_neg_eq ▸ ⟨he₀_pos, he₀A⟩)).ne (neg_eq_zero.mp hy_e₀),
      (hc_pos e₀ (hC_pos_eq ▸ ⟨he₀_pos, he₀A⟩)).ne.symm hy_e₀]
  · classical
    intro hacyc y z hy_nonneg _ hy_sum; by_contra hy_ne
    rw [show (∑ j : Empty, z j • b j) = 0 from Fintype.sum_empty _, add_zero] at hy_sum
    let d : ι → ℝ := fun e ↦ if he : e ∈ s then y ⟨e, he⟩ else 0
    have hd_nonneg : ∀ e, 0 ≤ d e := fun e ↦ by
      dsimp [d]; split_ifs with he; exacts [hy_nonneg ⟨e, he⟩, le_rfl]
    have hd_sub : Function.support d ⊆ (s : Set ι) := fun e he ↦ by_contra fun hnot ↦
      Function.mem_support.mp he (by dsimp [d]; split_ifs with h; exacts [(hnot h).elim, rfl])
    obtain ⟨⟨e₀, he₀⟩, hye₀⟩ := Function.ne_iff.mp hy_ne
    have hd_ne : (Function.support d).Nonempty :=
      ⟨e₀, Function.mem_support.mpr (by dsimp [d]; split_ifs; exact hye₀)⟩
    have hd_sum : ∑ e ∈ s, d e • (if e ∈ A then f e else -f e) = 0 := by
      rw [← hy_sum, ← Finset.sum_coe_sort s (fun e ↦ d e • (if e ∈ A then f e else -f e))]
      exact Fintype.sum_congr _ _ fun e ↦ by
        have hes : e.1 ∈ s := e.2; dsimp [d, a]; split_ifs <;> rfl
    exact positive_circuit_of_nonneg_dep_aux f s A (Function.support d).ncard d hd_nonneg
      hd_sub rfl hd_ne hd_sum hacyc

end MinorAndMotzkin

section RegionAcyclic

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Negative-side sign subset `A(Δ) = {e ∈ s | Δ ⊆ H_e⁻}` of a region `Δ`
(`\eqref{region-acyclic}`). -/
def regionSignSubset (f : ι → Module.Dual ℝ V) (s : Finset ι) (Δ : Set V) : Set ι :=
  {e ∈ (s : Set ι) | Δ ⊆ linHalfspaceNeg f e}
lemma regionSignSubset_def (f : ι → Module.Dual ℝ V) (s : Finset ι) (Δ : Set V) :
    regionSignSubset f s Δ = {e ∈ (s : Set ι) | Δ ⊆ linHalfspaceNeg f e} := by rfl
@[simp] theorem mem_regionSignSubset_iff {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {Δ : Set V} {e : ι} :
    e ∈ regionSignSubset f s Δ ↔ e ∈ s ∧ Δ ⊆ linHalfspaceNeg f e := by rfl

/-- A convex set disjoint from `ker φ` lies entirely in `{0 < φ}` or `{φ < 0}`. -/
theorem convex_subset_pos_or_neg_of_ne_zero {Δ : Set V} (hΔ_conv : Convex ℝ Δ)
    (φ : Module.Dual ℝ V) (hφ : ∀ x ∈ Δ, φ x ≠ 0) :
    Δ ⊆ {x | 0 < φ x} ∨ Δ ⊆ {x | φ x < 0} := by
  by_contra hnot; rw [not_or, not_subset, not_subset] at hnot
  obtain ⟨⟨x, hxΔ, hx_le⟩, ⟨y, hyΔ, hy_ge⟩⟩ := hnot
  have hx_neg : φ x < 0 := lt_of_le_of_ne (not_lt.mp hx_le) (hφ x hxΔ)
  have hy_pos : 0 < φ y := lt_of_le_of_ne (not_lt.mp hy_ge) (hφ y hyΔ).symm
  let t : ℝ := (-φ x) / (φ y - φ x)
  have hden : 0 < φ y - φ x := sub_pos.mpr (hx_neg.trans hy_pos)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_lt_one hden).mpr (by linarith)).le
  exact hφ _ (hΔ_conv hxΔ hyΔ h1t (div_pos (neg_pos.mpr hx_neg) hden).le (by ring)) (by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [t]; field_simp [hden.ne']; ring)

/-- Any point in the complement sharing the sign vector of a point in `Δ` lies in `Δ`. -/
theorem mem_region_of_same_signs {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {hf : ∀ e ∈ s, f e ≠ 0} (Δ : Region (linearArrFinset f s hf))
    {x₁ x₂ : V} (hx₁ : x₁ ∈ Δ) (hx₂_comp : ∀ e ∈ s, f e x₂ ≠ 0)
    (hsgn : ∀ e ∈ s, f e x₁ < 0 ↔ f e x₂ < 0) : x₂ ∈ Δ := by
  let seg : ℝ → V := fun t ↦ (1 - t) • x₁ + t • x₂
  have hseg_sub : seg '' Icc (0 : ℝ) 1 ⊆ setAffineComplement (linearArrFinset f s hf) := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_setAffineComplement_linearArrFinset_iff]; intro e hes h0
    have h1 := mem_setAffineComplement_linearArrFinset_iff.mp
      (Δ.subset_setAffineComplement hx₁) e hes
    have hval : f e (seg t) = (1 - t) * f e x₁ + t * f e x₂ := by
      simp [seg, map_add, map_smul, smul_eq_mul]
    rw [hval] at h0; rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at h0; exact h1 h0
    · rcases lt_or_gt_of_ne h1 with h1' | h1'
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) h1'.le,
          mul_neg_of_pos_of_neg ht0' ((hsgn e hes).mp h1')]
      · have h2 := lt_of_le_of_ne (not_lt.mp ((hsgn e hes).not.mp h1'.not_gt)) (hx₂_comp e hes).symm
        linarith [mul_nonneg (sub_nonneg.mpr ht1) h1'.le, mul_pos ht0' h2]
  have hcont : Continuous seg := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  rw [eq_regionOfPoint_of_mem hx₁, ← SetLike.mem_coe, coe_regionOfPoint]
  exact ((isConnected_Icc zero_le_one).image seg hcont.continuousOn).isPreconnected
    |>.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
    hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg]⟩

variable [FiniteDimensional ℝ V]

theorem region_subset_pos_or_neg_of_mem {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {hf : ∀ e ∈ s, f e ≠ 0} (Δ : Region (linearArrFinset f s hf)) {e : ι} (he : e ∈ s) :
    (Δ : Set V) ⊆ linHalfspacePos f e ∨ (Δ : Set V) ⊆ linHalfspaceNeg f e :=
  convex_subset_pos_or_neg_of_ne_zero Δ.convex (f e) fun _ hx ↦
    (mem_setAffineComplement_linearArrFinset_iff.mp (Δ.subset_setAffineComplement hx)) e he

theorem region_eq_of_regionSignSubset_eq {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {hf : ∀ e ∈ s, f e ≠ 0} {Δ₁ Δ₂ : Region (linearArrFinset f s hf)}
    (hEq : regionSignSubset f s (Δ₁ : Set V) = regionSignSubset f s (Δ₂ : Set V)) :
    Δ₁ = Δ₂ := by
  obtain ⟨x₁, hx₁⟩ := Δ₁.nonempty; obtain ⟨x₂, hx₂⟩ := Δ₂.nonempty
  have hx₂_Δ₁ : x₂ ∈ Δ₁ := mem_region_of_same_signs Δ₁ hx₁
    (mem_setAffineComplement_linearArrFinset_iff.mp (Δ₂.subset_setAffineComplement hx₂))
    fun e hes ↦ by
      have hmem : e ∈ regionSignSubset f s (Δ₁ : Set V) ↔
          e ∈ regionSignSubset f s (Δ₂ : Set V) := by rw [hEq]
      simp only [mem_regionSignSubset_iff, hes, true_and] at hmem
      exact ⟨fun h1 ↦ (hmem.mp ((region_subset_pos_or_neg_of_mem Δ₁ hes).resolve_left fun hp ↦
          lt_asymm h1 (mem_linHalfspacePos_iff.mp (hp hx₁)))) hx₂,
        fun h2 ↦ (hmem.mpr ((region_subset_pos_or_neg_of_mem Δ₂ hes).resolve_left fun hp ↦
          lt_asymm h2 (mem_linHalfspacePos_iff.mp (hp hx₂)))) hx₁⟩
  exact (eq_regionOfPoint_of_mem hx₂_Δ₁).trans (eq_regionOfPoint_of_mem hx₂).symm

theorem regionSignSubset_mem_acyclic {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {hf : ∀ e ∈ s, f e ≠ 0} (Δ : Region (linearArrFinset f s hf)) :
    regionSignSubset f s (Δ : Set V) ∈ acyclicReorientations (linearArrOM f s) := by
  classical
  rw [mem_acyclicReorientations_iff, linearArrOM_ground]
  obtain ⟨x, hx⟩ := Δ.nonempty
  refine ⟨fun _ he ↦ he.1, (exists_point_sign_iff_isAcyclic f s _).mp ⟨x, fun e hes ↦ ?_⟩⟩
  split_ifs with heA
  exacts [heA.2 hx,
    ((region_subset_pos_or_neg_of_mem Δ hes).resolve_right fun hn ↦ heA ⟨hes, hn⟩) hx]

theorem exists_region_of_acyclic {f : ι → Module.Dual ℝ V} {s : Finset ι}
    (hf : ∀ e ∈ s, f e ≠ 0) {A : Set ι}
    (hA : A ∈ acyclicReorientations (linearArrOM f s)) :
    ∃ Δ : Region (linearArrFinset f s hf), regionSignSubset f s (Δ : Set V) = A := by
  classical
  rw [mem_acyclicReorientations_iff, linearArrOM_ground, ← exists_point_sign_iff_isAcyclic] at hA
  obtain ⟨hAs, x, hx⟩ := hA
  have hx_comp : x ∈ setAffineComplement (linearArrFinset f s hf) :=
    mem_setAffineComplement_linearArrFinset_iff.mpr fun e hes ↦ by
      have hxi := hx e hes; split_ifs at hxi <;> [exact hxi.ne; exact hxi.ne']
  let Δ := regionOfPoint hx_comp; have hxΔ : x ∈ Δ := mem_regionOfPoint_self hx_comp
  refine ⟨Δ, Set.ext fun e ↦ ⟨fun ⟨hes, hneg⟩ ↦ by_contra fun heA ↦ ?_, fun heA ↦ ?_⟩⟩
  · have hxi := hx e hes; simp only [heA, ↓reduceIte] at hxi
    exact lt_asymm (mem_linHalfspaceNeg_iff.mp (hneg hxΔ)) hxi
  · have hes := hAs heA; have hxi := hx e hes; simp only [heA, ↓reduceIte] at hxi
    exact ⟨hes, (region_subset_pos_or_neg_of_mem Δ hes).resolve_left fun hp ↦
      lt_asymm (mem_linHalfspacePos_iff.mp (hp hxΔ)) hxi⟩

/-- `\eqref{region-acyclic}`: canonical bijection between regions of `linearArrFinset f s hf`
and acyclic reorientations of `linearArrOM f s`. -/
noncomputable def regionEquivAcyclic (f : ι → Module.Dual ℝ V) (s : Finset ι)
    (hf : ∀ e ∈ s, f e ≠ 0) :
    Region (linearArrFinset f s hf) ≃ acyclicReorientations (linearArrOM f s) where
  toFun Δ := ⟨regionSignSubset f s (Δ : Set V), regionSignSubset_mem_acyclic Δ⟩
  invFun A := (exists_region_of_acyclic hf A.2).choose
  left_inv Δ := region_eq_of_regionSignSubset_eq
    (exists_region_of_acyclic hf (regionSignSubset_mem_acyclic Δ)).choose_spec
  right_inv A := Subtype.ext (exists_region_of_acyclic hf A.2).choose_spec

@[simp] theorem regionEquivAcyclic_apply {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {hf : ∀ e ∈ s, f e ≠ 0} (Δ : Region (linearArrFinset f s hf)) :
    (regionEquivAcyclic f s hf Δ : Set ι) = regionSignSubset f s (Δ : Set V) := by rfl

end RegionAcyclic

end Papers.arxiv_2408_03719
