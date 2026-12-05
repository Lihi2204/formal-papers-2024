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

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.OrientedMatroid.SignedCircuit
public import PaperLib.Combinatorics.SignedMatroid.Orientation
public import Mathlib.Combinatorics.Matroid.Map

import Mathlib.Data.Finset.Sort

/-!
# Shared Definitions and Carrier Bridges for Oriented Matroids and NBC Subsets

Bridges between `OrientedMatroid.SignedMatroid` and `Matroid.Orientation`, establishes acyclicity,
reorientation, minor commutativity (`M.delete X |>.contract Y = M.contract Y |>.delete X`),
maximal-element broken circuits and NBC subsets (bridged via `OrderDual` to `Matroid.IsNBC`),
Oxley's Exercise 8 characterization of loopless contractions as flats, and ordered ground-set
prefixes for `arXiv:2408.03719`.
-/

public section

namespace Papers.arxiv_2408_03719

open Set

/-! ### 1. Bridges between `OrientedMatroid.SignedMatroid` and `Matroid.Orientation` -/

section SignedSetBridge

variable {α : Type*}

/-- Converts a `Matroid.SignedSet α` to an `OrientedMatroid.SignedSet α`. -/
def toOrientedSignedSet (X : Matroid.SignedSet α) : OrientedMatroid.SignedSet α where
  pos := X.pos
  neg := X.neg
  disjoint := X.disjoint

lemma toOrientedSignedSet_def (X : Matroid.SignedSet α) :
    toOrientedSignedSet X = ⟨X.pos, X.neg, X.disjoint⟩ := by rfl

@[simp] theorem toOrientedSignedSet_pos (X : Matroid.SignedSet α) :
    (toOrientedSignedSet X).pos = X.pos := by rfl

@[simp] theorem toOrientedSignedSet_neg (X : Matroid.SignedSet α) :
    (toOrientedSignedSet X).neg = X.neg := by rfl

@[simp] theorem toOrientedSignedSet_support (X : Matroid.SignedSet α) :
    (toOrientedSignedSet X).support = X.supp := by rfl

/-- Converts an `OrientedMatroid.SignedSet α` to a `Matroid.SignedSet α`. -/
def ofOrientedSignedSet (X : OrientedMatroid.SignedSet α) : Matroid.SignedSet α where
  pos := X.pos
  neg := X.neg
  disjoint := X.disjoint

lemma ofOrientedSignedSet_def (X : OrientedMatroid.SignedSet α) :
    ofOrientedSignedSet X = ⟨X.pos, X.neg, X.disjoint⟩ := by rfl

@[simp] theorem ofOrientedSignedSet_pos (X : OrientedMatroid.SignedSet α) :
    (ofOrientedSignedSet X).pos = X.pos := by rfl

@[simp] theorem ofOrientedSignedSet_neg (X : OrientedMatroid.SignedSet α) :
    (ofOrientedSignedSet X).neg = X.neg := by rfl

@[simp] theorem ofOrientedSignedSet_supp (X : OrientedMatroid.SignedSet α) :
    (ofOrientedSignedSet X).supp = X.support := by rfl

@[simp] theorem toOrientedSignedSet_ofOrientedSignedSet (X : OrientedMatroid.SignedSet α) :
    toOrientedSignedSet (ofOrientedSignedSet X) = X := by rfl

@[simp] theorem ofOrientedSignedSet_toOrientedSignedSet (X : Matroid.SignedSet α) :
    ofOrientedSignedSet (toOrientedSignedSet X) = X := by rfl

@[simp] theorem ofOrientedSignedSet_neg_eq (X : OrientedMatroid.SignedSet α) :
    ofOrientedSignedSet (-X) = -ofOrientedSignedSet X := by rfl

@[simp] theorem toOrientedSignedSet_neg_eq (X : Matroid.SignedSet α) :
    toOrientedSignedSet (-X) = -toOrientedSignedSet X := by rfl

@[simp] theorem ofOrientedSignedSet_empty :
    ofOrientedSignedSet (OrientedMatroid.SignedSet.empty : OrientedMatroid.SignedSet α) =
      0 := by rfl

private lemma ofOrientedSignedSet_injective :
    Function.Injective
      (ofOrientedSignedSet : OrientedMatroid.SignedSet α → Matroid.SignedSet α) := by
  intro X Y h
  ext1
  · exact congrArg Matroid.SignedSet.pos h
  · exact congrArg Matroid.SignedSet.neg h

/-- Reorientation of an `OrientedMatroid.SignedSet α` along `T`. -/
def reorientOrientedSignedSet (X : OrientedMatroid.SignedSet α) (T : Set α) :
    OrientedMatroid.SignedSet α :=
  toOrientedSignedSet ((ofOrientedSignedSet X).reorient T)

@[simp] theorem reorientOrientedSignedSet_pos (X : OrientedMatroid.SignedSet α) (T : Set α) :
    (reorientOrientedSignedSet X T).pos = (X.pos \ T) ∪ (X.neg ∩ T) := by rfl

@[simp] theorem reorientOrientedSignedSet_neg (X : OrientedMatroid.SignedSet α) (T : Set α) :
    (reorientOrientedSignedSet X T).neg = (X.neg \ T) ∪ (X.pos ∩ T) := by rfl

@[simp] theorem ofOrientedSignedSet_reorient (X : OrientedMatroid.SignedSet α) (T : Set α) :
    ofOrientedSignedSet (reorientOrientedSignedSet X T) =
      (ofOrientedSignedSet X).reorient T := by rfl

/-- Promotes `ℳ : OrientedMatroid.SignedMatroid α` to `ℳ.toMatroid.Orientation`. -/
def toMatroidOrientation (ℳ : OrientedMatroid.SignedMatroid α) : ℳ.toMatroid.Orientation where
  circuits := ofOrientedSignedSet '' {C | ℳ.IsCircuit C}
  isSignature_circuits := by
    refine ⟨?_, ?_, ?_⟩
    · rintro X ⟨C, hC, rfl⟩
      refine ⟨?_, ⟨-C, ℳ.isCircuit_neg hC, rfl⟩⟩
      change ℳ.toMatroid.IsCircuit (ofOrientedSignedSet C).supp
      rw [ofOrientedSignedSet_supp, ℳ.toMatroid_isCircuit_iff]
      exact ⟨C, hC, rfl⟩
    · intro S hS
      change ℳ.toMatroid.IsCircuit S at hS
      refine ⟨hS.nonempty, ?_⟩
      rw [ℳ.toMatroid_isCircuit_iff] at hS
      obtain ⟨C, hC, rfl⟩ := hS
      exact ⟨ofOrientedSignedSet C, ⟨C, hC, rfl⟩, rfl⟩
    · rintro X ⟨C₁, hC₁, rfl⟩ Y ⟨C₂, hC₂, rfl⟩ hsupp
      have hsupp' : C₁.support = C₂.support := by simpa using hsupp
      rcases ℳ.eq_or_eq_neg_of_support_eq hC₁ hC₂ hsupp' with h | h
      · exact Or.inl (congrArg ofOrientedSignedSet h.symm)
      · exact Or.inr (by rw [h, ofOrientedSignedSet_neg_eq, neg_neg])
  circuit_elim := by
    rintro X Y ⟨C₀, hC₀, rfl⟩ ⟨C₁, hC₁, rfl⟩ hne hneg e ⟨he0, he1⟩
    have hne' : C₀ ≠ -C₁ := fun h ↦ by
      apply hneg
      rw [h, ofOrientedSignedSet_neg_eq, neg_neg]
    obtain ⟨C, hC, hp, hn⟩ := ℳ.circuit_elim hC₀ hC₁ hne' he0 he1
    exact ⟨ofOrientedSignedSet C, ⟨C, hC, rfl⟩, hp, hn⟩

@[simp] theorem mem_toMatroidOrientation_circuits_iff (ℳ : OrientedMatroid.SignedMatroid α)
    {C : Matroid.SignedSet α} :
    C ∈ (toMatroidOrientation ℳ).circuits ↔ ℳ.IsCircuit (toOrientedSignedSet C) := by
  change C ∈ ofOrientedSignedSet '' {X | ℳ.IsCircuit X} ↔ _
  refine ⟨?_, fun h ↦ ⟨toOrientedSignedSet C, h, rfl⟩⟩
  rintro ⟨X, hX, rfl⟩
  exact hX

/-- Converts a finite `Matroid.Orientation` back to an `OrientedMatroid.SignedMatroid α`. -/
def ofMatroidOrientation {M : Matroid α} [M.Finite] (O : M.Orientation) :
    OrientedMatroid.SignedMatroid α where
  E := M.E
  finite_ground := M.ground_finite
  IsCircuit C := ofOrientedSignedSet C ∈ O.circuits
  subset_ground C hC := (O.isCircuit_of_mem hC).subset_ground
  not_isCircuit_empty h := by
    change (0 : Matroid.SignedSet α) ∈ O.circuits at h
    exact M.empty_not_isCircuit (Matroid.SignedSet.supp_zero ▸ O.isCircuit_of_mem h)
  isCircuit_neg C hC := O.neg_mem hC
  eq_or_eq_neg_of_subset C₁ C₂ h₁ h₂ hsub := by
    have hs1 := O.isCircuit_of_mem h₁
    have hs2 := O.isCircuit_of_mem h₂
    have heq := hs1.eq_of_subset_isCircuit hs2 hsub
    rcases O.eq_or_eq_neg_of_supp_eq h₁ h₂ heq with h | h
    · exact Or.inl (ofOrientedSignedSet_injective h.symm)
    · refine Or.inr (ofOrientedSignedSet_injective ?_)
      rw [ofOrientedSignedSet_neg_eq, h, neg_neg]
  circuit_elim C₁ C₂ e h₁ h₂ hne he₁ he₂ := by
    by_cases heq : C₂ = C₁
    · subst heq
      exact False.elim (Set.disjoint_left.mp C₂.disjoint he₁ he₂)
    · have hne' : ofOrientedSignedSet C₂ ≠ ofOrientedSignedSet C₁ :=
        fun h ↦ heq (ofOrientedSignedSet_injective h)
      have hneg' : ofOrientedSignedSet C₂ ≠ -ofOrientedSignedSet C₁ := fun h ↦ by
        apply hne
        apply ofOrientedSignedSet_injective
        rw [ofOrientedSignedSet_neg_eq, ← neg_inj, neg_neg, ← h]
      obtain ⟨C, hC, hp, hn⟩ := O.circuit_elim h₁ h₂ hne' hneg' ⟨he₁, he₂⟩
      exact ⟨toOrientedSignedSet C, hC, hp, hn⟩

@[simp] theorem ofMatroidOrientation_ground {M : Matroid α} [M.Finite] (O : M.Orientation) :
    (ofMatroidOrientation O).E = M.E := by rfl

@[simp] theorem ofMatroidOrientation_isCircuit_iff {M : Matroid α} [M.Finite]
    (O : M.Orientation) {C : OrientedMatroid.SignedSet α} :
    (ofMatroidOrientation O).IsCircuit C ↔ ofOrientedSignedSet C ∈ O.circuits := by rfl

@[simp] theorem ofMatroidOrientation_toMatroid {M : Matroid α} [M.Finite] (O : M.Orientation) :
    (ofMatroidOrientation O).toMatroid = M := by
  refine Matroid.ext_isCircuit rfl fun S _ ↦ ?_
  rw [OrientedMatroid.SignedMatroid.toMatroid_isCircuit_iff]
  refine ⟨fun ⟨C, hC, hEq⟩ ↦ hEq ▸ O.isCircuit_of_mem hC, fun hS ↦ ?_⟩
  obtain ⟨C, hC, rfl⟩ := O.exists_mem_circuits hS
  exact ⟨toOrientedSignedSet C, hC, rfl⟩

end SignedSetBridge

/-! ### 2. Acyclic Orientations, Reorientations, and Minor Commutativity -/

section AcyclicAndMinors

variable {α : Type*} {M : Matroid α}

/-- An orientation `O` of `M` is *acyclic* if it has no positive signed circuit. -/
def IsAcyclic (O : M.Orientation) : Prop :=
  ∀ C ∈ O.circuits, ¬ C.IsPositive

lemma isAcyclic_def (O : M.Orientation) :
    IsAcyclic O ↔ ∀ C ∈ O.circuits, ¬ C.IsPositive := by rfl

theorem isAcyclic_iff (O : M.Orientation) :
    IsAcyclic O ↔ ∀ C ∈ O.circuits, ¬ C.IsPositive := by rfl

/-- An `OrientedMatroid.SignedMatroid α` is acyclic if it has no positive signed circuit. -/
def IsAcyclicSM (ℳ : OrientedMatroid.SignedMatroid α) : Prop :=
  ∀ C, ℳ.IsCircuit C → C.neg ≠ ∅

lemma isAcyclicSM_def (ℳ : OrientedMatroid.SignedMatroid α) :
    IsAcyclicSM ℳ ↔ ∀ C, ℳ.IsCircuit C → C.neg ≠ ∅ := by rfl

/-- Reorientation of `ℳ : OrientedMatroid.SignedMatroid α` along `T`. -/
def reorientSM (ℳ : OrientedMatroid.SignedMatroid α) (T : Set α) :
    OrientedMatroid.SignedMatroid α :=
  @ofMatroidOrientation α ℳ.toMatroid ℳ.instFiniteToMatroid
    ((toMatroidOrientation ℳ).reorient T)

theorem isAcyclic_toMatroidOrientation_iff (ℳ : OrientedMatroid.SignedMatroid α) :
    IsAcyclic (toMatroidOrientation ℳ) ↔ IsAcyclicSM ℳ := by
  constructor
  · intro h C hC hn
    exact h (ofOrientedSignedSet C) ((mem_toMatroidOrientation_circuits_iff ℳ).mpr hC) hn
  · rintro h C hC hn
    exact h (toOrientedSignedSet C) ((mem_toMatroidOrientation_circuits_iff ℳ).mp hC) hn

/-- The collection `A(M)` of acyclic reorientations `A ⊆ M.E` of an orientation `O`. -/
def acyclicReorientations (O : M.Orientation) : Set (Set α) :=
  {A | A ⊆ M.E ∧ IsAcyclic (O.reorient A)}

lemma acyclicReorientations_def (O : M.Orientation) :
    acyclicReorientations O = {A | A ⊆ M.E ∧ IsAcyclic (O.reorient A)} := by rfl

@[simp] theorem mem_acyclicReorientations_iff {O : M.Orientation} {A : Set α} :
    A ∈ acyclicReorientations O ↔ A ⊆ M.E ∧ IsAcyclic (O.reorient A) := by rfl

/-- The collection `A(M)` for an `OrientedMatroid.SignedMatroid α`. -/
def acyclicReorientationsSM (ℳ : OrientedMatroid.SignedMatroid α) : Set (Set α) :=
  {A | A ⊆ ℳ.E ∧ IsAcyclicSM (reorientSM ℳ A)}

lemma acyclicReorientationsSM_def (ℳ : OrientedMatroid.SignedMatroid α) :
    acyclicReorientationsSM ℳ = {A | A ⊆ ℳ.E ∧ IsAcyclicSM (reorientSM ℳ A)} := by rfl

theorem acyclicReorientationsSM_eq (ℳ : OrientedMatroid.SignedMatroid α) :
    acyclicReorientationsSM ℳ = acyclicReorientations (toMatroidOrientation ℳ) := by
  ext A
  simp only [acyclicReorientationsSM_def, acyclicReorientations_def, mem_ofPred_eq,
    ℳ.toMatroid_ground]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h C hC hn
    exact h (toOrientedSignedSet C) (by simpa [reorientSM] using hC) hn
  · intro h C hC hn
    exact h (ofOrientedSignedSet C) (by simpa [reorientSM] using hC) hn

theorem reorient_reorient_eq_symmDiff (O : M.Orientation) (A B : Set α) :
    (O.reorient A).reorient B = O.reorient (symmDiff A B) := by
  ext C
  rw [Matroid.Orientation.mem_reorient_circuits_iff,
    Matroid.Orientation.mem_reorient_circuits_iff,
    Matroid.Orientation.mem_reorient_circuits_iff]
  have hreor : (C.reorient B).reorient A = C.reorient (symmDiff A B) := by
    apply Matroid.SignedSet.ext_apply
    intro e
    by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;>
      simp [heA, heB, mem_symmDiff]
  rw [hreor]

theorem isAcyclic_reorient_reorient (O : M.Orientation) (A B : Set α) :
    IsAcyclic ((O.reorient A).reorient B) ↔ IsAcyclic (O.reorient (symmDiff A B)) := by
  rw [reorient_reorient_eq_symmDiff]

theorem isAcyclic_reorient_insert_iff (O : M.Orientation) {A : Set α} {e : α} (he : e ∉ A) :
    IsAcyclic (O.reorient (insert e A)) ↔ IsAcyclic ((O.reorient A).reorient {e}) := by
  have hsym : symmDiff A {e} = insert e A := by
    ext x
    simp only [mem_symmDiff, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro (⟨hxA, _⟩ | ⟨rfl, _⟩) <;> [exact Or.inr hxA; exact Or.inl rfl]
    · rintro (rfl | hxA)
      · exact Or.inr ⟨rfl, he⟩
      · exact Or.inl ⟨hxA, fun h ↦ he (h ▸ hxA)⟩
  rw [isAcyclic_reorient_reorient, hsym]

/-- If `M` has a loop, then `O` has no acyclic reorientations. -/
theorem acyclicReorientations_eq_empty_of_isLoop (O : M.Orientation) {e : α} (he : M.IsLoop e) :
    acyclicReorientations O = ∅ := by
  ext A
  simp only [mem_acyclicReorientations_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hacyc
  obtain ⟨C, hC, hsupp⟩ := O.exists_mem_circuits he.isCircuit
  have hC_reor : C.reorient A ∈ (O.reorient A).circuits :=
    Matroid.Orientation.mem_reorient_circuits_iff.mpr (by simpa using hC)
  have hsupp_reor : (C.reorient A).supp = {e} := by simp [hsupp]
  have he_supp : e ∈ (C.reorient A).supp := by simp [hsupp_reor]
  rcases he_supp with hep | hen
  · apply hacyc (C.reorient A) hC_reor
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hxn
    have hx_eq : x = e := by
      simpa [hsupp_reor] using (C.reorient A).neg_subset_supp hxn
    exact (C.reorient A).notMem_neg_of_mem_pos hep (hx_eq ▸ hxn)
  · apply hacyc (-(C.reorient A)) ((O.reorient A).neg_mem hC_reor)
    ext x
    simp only [mem_empty_iff_false, iff_false, Matroid.SignedSet.neg_neg_set]
    intro hxp
    have hx_eq : x = e := by
      simpa [hsupp_reor] using (C.reorient A).pos_subset_supp hxp
    exact (C.reorient A).notMem_pos_of_mem_neg hen (hx_eq ▸ hxp)

section FinitaryMinors

variable [M.Finitary]

theorem isAcyclic_delete (O : M.Orientation) (X : Set α) (h : IsAcyclic O) :
    IsAcyclic (O.delete X) := by
  intro C hC
  exact h C ((Matroid.Orientation.mem_delete_circuits_iff O X).mp hC).1

theorem reorient_delete_circuits (O : M.Orientation) (T X : Set α) :
    ((O.reorient T).delete X).circuits = ((O.delete X).reorient T).circuits := by
  ext C
  simp only [Matroid.Orientation.mem_delete_circuits_iff,
    Matroid.Orientation.mem_reorient_circuits_iff, Matroid.SignedSet.reorient_supp]

theorem reorient_delete_eq (O : M.Orientation) (T X : Set α) :
    (O.reorient T).delete X = (O.delete X).reorient T := by
  ext C
  rw [reorient_delete_circuits]

theorem reorient_contract_circuits (O : M.Orientation) {T Y : Set α} (hTY : Disjoint T Y) :
    ((O.reorient T).contract Y).circuits = ((O.contract Y).reorient T).circuits := by
  ext C'
  simp only [Matroid.Orientation.mem_contract_circuits_iff,
    Matroid.Orientation.mem_reorient_circuits_iff]
  have hsdiff_reor : ∀ C : Matroid.SignedSet α,
      (C.reorient T).sdiff Y = (C.sdiff Y).reorient T := fun C ↦ by
    apply Matroid.SignedSet.ext_apply
    intro e
    by_cases heY : e ∈ Y
    · have heT : e ∉ T := disjoint_right.mp hTY heY
      simp [heY, heT]
    · by_cases heT : e ∈ T <;> simp [heY, heT]
  constructor
  · rintro ⟨hC's, C, hC, rfl⟩
    exact ⟨by simpa only [hsdiff_reor, Matroid.SignedSet.reorient_supp] using hC's,
      C.reorient T, hC, (hsdiff_reor C).symm⟩
  · rintro ⟨hC's, C, hC, hEq⟩
    have hC's' : (M.contract Y).IsCircuit C'.supp := by
      simpa only [Matroid.SignedSet.reorient_supp] using hC's
    refine ⟨hC's', C.reorient T, by simpa using hC, ?_⟩
    have hreor := congrArg (fun Z : Matroid.SignedSet α ↦ Z.reorient T) hEq
    simpa [hsdiff_reor] using hreor

theorem reorient_contract_eq (O : M.Orientation) {T Y : Set α} (hTY : Disjoint T Y) :
    (O.reorient T).contract Y = (O.contract Y).reorient T := by
  ext C
  rw [reorient_contract_circuits O hTY]

theorem reorient_delete_of_subset (O : M.Orientation) {T X : Set α} (hTX : T ⊆ X) :
    ((O.reorient T).delete X).circuits = (O.delete X).circuits := by
  ext C
  rw [reorient_delete_circuits, Matroid.Orientation.mem_reorient_circuits_iff]
  have hreor_eq : ∀ Z ∈ (O.delete X).circuits, Z.reorient T = Z := fun Z hZ ↦ by
    have hdisj : Disjoint Z.supp X :=
      ((Matroid.Orientation.mem_delete_circuits_iff O X).mp hZ).2
    apply Matroid.SignedSet.ext_apply
    intro e
    by_cases heT : e ∈ T
    · have heS : e ∉ Z.supp := disjoint_right.mp hdisj (hTX heT)
      simp [heT, Matroid.SignedSet.apply_of_notMem_supp heS]
    · simp [heT]
  constructor
  · intro hC
    have hdisj : Disjoint (C.reorient T).supp X :=
      ((Matroid.Orientation.mem_delete_circuits_iff O X).mp hC).2
    rw [Matroid.SignedSet.reorient_supp] at hdisj
    have hC' : C.reorient T = C := by
      apply Matroid.SignedSet.ext_apply
      intro e
      by_cases heT : e ∈ T
      · have heS : e ∉ C.supp := disjoint_right.mp hdisj (hTX heT)
        simp [heT, Matroid.SignedSet.apply_of_notMem_supp heS]
      · simp [heT]
    rwa [hC'] at hC
  · intro hC
    rwa [hreor_eq C hC]

theorem delete_contract_circuits_comm (O : M.Orientation) {X Y : Set α} (hXY : Disjoint X Y) :
    ((O.delete X).contract Y).circuits = ((O.contract Y).delete X).circuits := by
  ext C'
  simp only [Matroid.Orientation.mem_contract_circuits_iff,
    Matroid.Orientation.mem_delete_circuits_iff]
  have heqM : (M.delete X).contract Y = (M.contract Y).delete X :=
    (M.contract_delete_comm hXY.symm).symm
  constructor
  · rintro ⟨hC's, C, ⟨hC, hCX⟩, rfl⟩
    have hC's' : ((M.contract Y).delete X).IsCircuit (C.sdiff Y).supp := heqM ▸ hC's
    rw [Matroid.delete_isCircuit_iff] at hC's'
    exact ⟨⟨hC's'.1, C, hC, rfl⟩, hC's'.2⟩
  · rintro ⟨⟨hC's, C, hC, rfl⟩, hdisj⟩
    have hC's' : ((M.delete X).contract Y).IsCircuit (C.sdiff Y).supp := by
      rw [heqM, Matroid.delete_isCircuit_iff]
      exact ⟨hC's, hdisj⟩
    have hCX : Disjoint C.supp X := by
      rw [Matroid.SignedSet.supp_sdiff] at hdisj
      exact Set.disjoint_left.mpr fun e heC heX ↦
        Set.disjoint_left.mp hdisj ⟨heC, Set.disjoint_left.mp hXY heX⟩ heX
    exact ⟨hC's', C, ⟨hC, hCX⟩, rfl⟩

theorem isAcyclic_delete_contract_comm (O : M.Orientation) {X Y : Set α} (hXY : Disjoint X Y) :
    IsAcyclic ((O.delete X).contract Y) ↔ IsAcyclic ((O.contract Y).delete X) := by
  simp only [isAcyclic_def, delete_contract_circuits_comm O hXY]

theorem delete_delete_circuits (O : M.Orientation) (X Y : Set α) :
    ((O.delete X).delete Y).circuits = (O.delete (X ∪ Y)).circuits := by
  ext C
  simp only [Matroid.Orientation.mem_delete_circuits_iff, disjoint_union_right]
  tauto

theorem contract_contract_circuits (O : M.Orientation) (X Y : Set α) :
    ((O.contract X).contract Y).circuits = (O.contract (X ∪ Y)).circuits := by
  let M' := M.contract (X ∪ Y)
  have hM' : (M.contract X).contract Y = M' := M.contract_contract X Y
  let 𝒟 := (O.contract (X ∪ Y)).cocircuits
  have h𝒟 : Matroid.SignedSet.IsSignature {K | M'✶.IsCircuit K} 𝒟 := by
    simpa [M', ← Matroid.isCocircuit_def] using (O.contract (X ∪ Y)).isSignature_cocircuits
  have h𝒪₁ : Matroid.SignedSet.IsSignature {K | M'✶.IsCocircuit K}
      ((O.contract X).contract Y).circuits := by
    have hs := ((O.contract X).contract Y).isSignature_circuits
    simpa [M', hM', Matroid.isCocircuit_def, Matroid.dual_dual] using hs
  have h𝒪₂ : Matroid.SignedSet.IsSignature {K | M'✶.IsCocircuit K}
      (O.contract (X ∪ Y)).circuits := by
    have hs := (O.contract (X ∪ Y)).isSignature_circuits
    simpa [M', Matroid.isCocircuit_def, Matroid.dual_dual] using hs
  have hcocirc : ((O.contract X).contract Y).cocircuits = 𝒟 := by
    ext D
    simp only [𝒟, Matroid.Orientation.mem_contract_cocircuits_iff, disjoint_union_right]
    tauto
  have horth₁ : ∀ D ∈ 𝒟, ∀ C ∈ ((O.contract X).contract Y).circuits, D.Orthogonal C := by
    intro D hD C hC
    rw [← hcocirc] at hD
    exact (((O.contract X).contract Y).orthogonal_of_mem hC hD).symm
  have horth₂ : ∀ D ∈ 𝒟, ∀ C ∈ (O.contract (X ∪ Y)).circuits, D.Orthogonal C := by
    intro D hD C hC
    exact ((O.contract (X ∪ Y)).orthogonal_of_mem hC hD).symm
  have h1 := Matroid.signature_cocircuits_unique h𝒟 h𝒪₁ horth₁
  have h2 := Matroid.signature_cocircuits_unique h𝒟 h𝒪₂ horth₂
  exact h1.trans h2.symm

end FinitaryMinors

end AcyclicAndMinors

/-! ### 3. Max-Order Broken Circuits, NBC Subsets, and Oxley Exercise 8 -/

section NBCMax

variable {α : Type*} [LinearOrder α] {M : Matroid α} {B C I J : Set α} {e : α}

/-- A subset `B` is a maximal-element broken circuit of `M` if `B = C \ {e}` for a circuit `C`
of `M` whose greatest element is `e`. -/
def IsBrokenCircuitMax (M : Matroid α) (B : Set α) : Prop :=
  ∃ C e, M.IsCircuit C ∧ IsGreatest C e ∧ B = C \ {e}

lemma isBrokenCircuitMax_def (M : Matroid α) (B : Set α) :
    IsBrokenCircuitMax M B ↔ ∃ C e, M.IsCircuit C ∧ IsGreatest C e ∧ B = C \ {e} := by rfl

/-- A subset `I ⊆ M.E` is no-broken-circuit (`IsNBCMax`) in `M` if it contains no maximal-element
broken circuit of `M`. -/
def IsNBCMax (M : Matroid α) (I : Set α) : Prop :=
  I ⊆ M.E ∧ ∀ ⦃B : Set α⦄, IsBrokenCircuitMax M B → ¬ B ⊆ I

lemma isNBCMax_def (M : Matroid α) (I : Set α) :
    IsNBCMax M I ↔ I ⊆ M.E ∧ ∀ ⦃B : Set α⦄, IsBrokenCircuitMax M B → ¬ B ⊆ I := by rfl

/-- The collection `NBC(M)` of all `IsNBCMax` subsets of `M`. -/
def nbcSubsets (M : Matroid α) : Set (Set α) := {I | IsNBCMax M I}

lemma nbcSubsets_def (M : Matroid α) : nbcSubsets M = {I | IsNBCMax M I} := by rfl

@[simp] theorem mem_nbcSubsets_iff {M : Matroid α} {I : Set α} :
    I ∈ nbcSubsets M ↔ IsNBCMax M I := by rfl

lemma IsNBCMax.subset_ground (hI : IsNBCMax M I) : I ⊆ M.E := hI.1

lemma IsNBCMax.subset (hJ : IsNBCMax M J) (hIJ : I ⊆ J) : IsNBCMax M I :=
  ⟨hIJ.trans hJ.1, fun _ hB hBI ↦ hJ.2 hB (hBI.trans hIJ)⟩

omit [LinearOrder α] in
private lemma ofDual_image_toDual (S : Set α) :
    OrderDual.ofDual '' (OrderDual.toDual '' S) = S := by
  ext x
  simp

omit [LinearOrder α] in
private lemma toDual_image_ofDual (S : Set αᵒᵈ) :
    OrderDual.toDual '' (OrderDual.ofDual '' S) = S := by
  ext x
  simp

omit [LinearOrder α] in
private lemma mapEquiv_toDual_isCircuit_iff {C : Set α} :
    (M.mapEquiv OrderDual.toDual).IsCircuit (OrderDual.toDual '' C) ↔ M.IsCircuit C := by
  rw [Matroid.isCircuit_def, Matroid.isCircuit_def]
  simp only [Minimal, Matroid.mapEquiv_dep_iff, OrderDual.toDual_symm_eq]
  constructor
  · rintro ⟨hdep, hmin⟩
    rw [ofDual_image_toDual] at hdep
    refine ⟨hdep, fun D hD hDC ↦ ?_⟩
    have hD' : M.Dep (OrderDual.ofDual '' (OrderDual.toDual '' D)) := by
      rwa [ofDual_image_toDual]
    have h1 := hmin hD' (Set.image_mono hDC)
    exact (Set.image_subset_image_iff OrderDual.toDual.injective).mp h1
  · rintro ⟨hdep, hmin⟩
    refine ⟨by rwa [ofDual_image_toDual], fun D' hD' hD'C ↦ ?_⟩
    have hD_sub : OrderDual.ofDual '' D' ⊆ C := by
      simpa only [ofDual_image_toDual] using Set.image_mono (f := OrderDual.ofDual) hD'C
    have h1 := Set.image_mono (f := OrderDual.toDual) (hmin hD' hD_sub)
    simpa only [toDual_image_ofDual] using h1

theorem isBrokenCircuitMax_iff_mapEquiv :
    IsBrokenCircuitMax M B ↔
      (M.mapEquiv OrderDual.toDual).IsBrokenCircuit (OrderDual.toDual '' B) := by
  rw [isBrokenCircuitMax_def, Matroid.isBrokenCircuit_def]
  constructor
  · rintro ⟨C, e, hC, he, rfl⟩
    refine ⟨OrderDual.toDual '' C, OrderDual.toDual e, mapEquiv_toDual_isCircuit_iff.mpr hC,
      ⟨mem_image_of_mem _ he.1, ?_⟩, ?_⟩
    · rintro _ ⟨x, hxC, rfl⟩
      exact OrderDual.toDual_le_toDual.mpr (he.2 hxC)
    · ext x
      simp only [mem_image, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨hyC, hye⟩, rfl⟩
        exact ⟨⟨y, hyC, rfl⟩, fun h ↦ hye (OrderDual.toDual.injective h)⟩
      · rintro ⟨⟨y, hyC, rfl⟩, hne⟩
        exact ⟨y, ⟨hyC, fun h ↦ hne (congrArg OrderDual.toDual h)⟩, rfl⟩
  · rintro ⟨C', e', hC', he', hB'⟩
    let C := OrderDual.toDual.symm '' C'
    let e := OrderDual.toDual.symm e'
    have hC'_eq : OrderDual.toDual '' C = C' := Equiv.image_symm_image OrderDual.toDual C'
    have hC : M.IsCircuit C := mapEquiv_toDual_isCircuit_iff.mp (hC'_eq ▸ hC')
    refine ⟨C, e, hC, ⟨mem_image_of_mem _ he'.1, ?_⟩, ?_⟩
    · rintro x ⟨y, hyC', rfl⟩
      exact OrderDual.ofDual_le_ofDual.mpr (he'.2 hyC')
    · have hB'_eq : OrderDual.toDual '' (C \ {e}) = C' \ {e'} := by
        ext z
        simp only [mem_image, mem_sdiff, mem_singleton_iff, C, e]
        constructor
        · rintro ⟨y, ⟨⟨w, hw, rfl⟩, hne⟩, rfl⟩
          exact ⟨hw, fun h ↦ hne (congrArg OrderDual.toDual.symm h)⟩
        · rintro ⟨hzC', hne⟩
          exact ⟨OrderDual.toDual.symm z, ⟨⟨z, hzC', rfl⟩,
            fun h ↦ hne (OrderDual.toDual.symm.injective h)⟩, rfl⟩
      rw [← hB'_eq] at hB'
      exact Set.image_injective.mpr OrderDual.toDual.injective hB'

theorem isNBCMax_iff_mapEquiv :
    IsNBCMax M I ↔ (M.mapEquiv OrderDual.toDual).IsNBC (OrderDual.toDual '' I) := by
  rw [isNBCMax_def, Matroid.isNBC_def, Matroid.mapEquiv_ground_eq,
    Set.image_subset_image_iff OrderDual.toDual.injective]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h B' hB' hsub
    let B := OrderDual.toDual.symm '' B'
    have hB_eq : OrderDual.toDual '' B = B' := Equiv.image_symm_image OrderDual.toDual B'
    refine h (isBrokenCircuitMax_iff_mapEquiv.mpr (hB_eq ▸ hB')) ?_
    rwa [← Set.image_subset_image_iff OrderDual.toDual.injective, hB_eq]
  · intro h B hB hsub
    exact h (isBrokenCircuitMax_iff_mapEquiv.mp hB) (Set.image_mono hsub)

@[simp] theorem isNBCMax_empty_iff_loopless : IsNBCMax M ∅ ↔ M.Loopless := by
  rw [isNBCMax_iff_mapEquiv, Set.image_empty, Matroid.isNBC_empty_iff_loopless]
  simp only [Matroid.loopless_iff_forall_not_isLoop, Matroid.mapEquiv_ground_eq]
  constructor
  · intro h e heE hloop
    have h1 : (M.mapEquiv OrderDual.toDual).IsLoop (OrderDual.toDual e) := by
      rw [← Matroid.singleton_isCircuit, ← Set.image_singleton]
      exact mapEquiv_toDual_isCircuit_iff.mpr hloop.isCircuit
    exact h (OrderDual.toDual e) ⟨e, heE, rfl⟩ h1
  · rintro h e' ⟨e, heE, rfl⟩ hloop
    have h1 : M.IsLoop e := by
      rw [← Matroid.singleton_isCircuit]
      refine mapEquiv_toDual_isCircuit_iff.mp ?_
      rw [Set.image_singleton]
      exact hloop.isCircuit
    exact h e heE h1

theorem IsNBCMax.indep [M.Finitary] (hI : IsNBCMax M I) : M.Indep I := by
  have h1 := ((isNBCMax_iff_mapEquiv.mp hI).indep)
  rw [Matroid.mapEquiv_indep_iff, OrderDual.toDual_symm_eq, ofDual_image_toDual] at h1
  exact h1

theorem nbcSubsets_eq_empty_of_isLoop {M : Matroid α} {e : α} (he : M.IsLoop e) :
    nbcSubsets M = ∅ := by
  ext I
  simp only [mem_nbcSubsets_iff, mem_empty_iff_false, iff_false]
  intro hI
  exact hI.2 ⟨{e}, e, he.isCircuit, ⟨mem_singleton e, fun _ hy ↦ (mem_singleton_iff.mp hy).le⟩,
    by simp⟩ (empty_subset I)

end NBCMax

/-! ### 4. Oxley (2011, p. 105 Ex. 8) and Ordered Ground-Set Prefixes -/

section OxleyAndPrefixes

variable {α : Type*} {M : Matroid α}

/-- Oxley (2011, p. 105, Exercise 8): For `F ⊆ M.E`, `M.contract F` is loopless iff
`F` is a flat of `M`. -/
theorem isLoopless_contract_iff_isFlat {F : Set α} (hFE : F ⊆ M.E) :
    (M.contract F).Loopless ↔ M.IsFlat F := by
  rw [Matroid.loopless_iff_forall_not_isLoop, Matroid.isFlat_iff_closure_eq]
  constructor
  · intro h
    refine Subset.antisymm (fun e hecl ↦ ?_) (M.subset_closure F hFE)
    by_contra heF
    exact h e ⟨M.mem_ground_of_mem_closure hecl, heF⟩
      (Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hecl, heF⟩)
  · intro h e _ hloop
    rw [Matroid.contract_isLoop_iff_mem_closure, h] at hloop
    exact hloop.2 hloop.1

/-- Minor form of Oxley's Exercise 8: for `D ⊆ M.E` and `C ⊆ (M.delete D).E`,
`(M.delete D).contract C` is loopless iff `C` is a flat of `M.delete D`. -/
theorem isLoopless_delete_contract_iff_isFlat {D C : Set α} (hC : C ⊆ (M.delete D).E) :
    ((M.delete D).contract C).Loopless ↔ (M.delete D).IsFlat C :=
  isLoopless_contract_iff_isFlat hC

variable [LinearOrder α]

/-- The ordered `k`-th element `e_k` (`k < s.card`, 0-indexed) of a finite ordered finset `s`. -/
def orderElem (s : Finset α) {k : ℕ} (hk : k < s.card) : α :=
  s.orderEmbOfFin rfl ⟨k, hk⟩

lemma orderElem_def (s : Finset α) {k : ℕ} (hk : k < s.card) :
    orderElem s hk = s.orderEmbOfFin rfl ⟨k, hk⟩ := by rfl

lemma orderElem_mem {s : Finset α} {k : ℕ} (hk : k < s.card) : orderElem s hk ∈ s :=
  Finset.orderEmbOfFin_mem s rfl ⟨k, hk⟩

/-- The prefix `E_k = {e_1, ..., e_k}` (first `k` elements) of a finite ordered finset `s`. -/
def orderPrefix (s : Finset α) (k : ℕ) : Set α :=
  {x | ∃ i : Fin s.card, i.1 < k ∧ s.orderEmbOfFin rfl i = x}

lemma orderPrefix_def (s : Finset α) (k : ℕ) :
    orderPrefix s k = {x | ∃ i : Fin s.card, i.1 < k ∧ s.orderEmbOfFin rfl i = x} := by rfl

@[simp] theorem orderPrefix_zero (s : Finset α) : orderPrefix s 0 = ∅ := by
  ext x
  simp [orderPrefix_def]

theorem orderPrefix_subset (s : Finset α) (k : ℕ) : orderPrefix s k ⊆ (s : Set α) := by
  rintro x ⟨i, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem s rfl i)

theorem orderPrefix_card (s : Finset α) : orderPrefix s s.card = (s : Set α) := by
  refine Subset.antisymm (orderPrefix_subset s s.card) fun x hx ↦ ?_
  have hr : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨i, rfl⟩ := hr
  exact ⟨i, i.isLt, rfl⟩

theorem orderPrefix_succ {s : Finset α} {k : ℕ} (hk : k < s.card) :
    orderPrefix s (k + 1) = insert (orderElem s hk) (orderPrefix s k) := by
  ext x
  simp only [orderPrefix_def, mem_ofPred_eq, mem_insert_iff, orderElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact Or.inr ⟨i, hlt, rfl⟩
    · exact Or.inl (congrArg (s.orderEmbOfFin rfl) (Fin.ext heq))
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

theorem orderElem_notMem_orderPrefix {s : Finset α} {k : ℕ} (hk : k < s.card) :
    orderElem s hk ∉ orderPrefix s k := by
  rintro ⟨i, hi, heq⟩
  have hfin : i = ⟨k, hk⟩ := (s.orderEmbOfFin rfl).injective heq
  have hi' := congrArg Fin.val hfin
  dsimp only at hi'
  omega

theorem lt_orderElem_of_mem_orderPrefix {s : Finset α} {k : ℕ} (hk : k < s.card) {x : α}
    (hx : x ∈ orderPrefix s k) : x < orderElem s hk := by
  obtain ⟨i, hi, rfl⟩ := hx
  exact (s.orderEmbOfFin rfl).strictMono hi

theorem orderElem_lt_of_mem_sdiff_orderPrefix_succ {s : Finset α} {k : ℕ} (hk : k < s.card)
    {x : α} (hx : x ∈ (s : Set α) \ orderPrefix s (k + 1)) : orderElem s hk < x := by
  have hxs : x ∈ (s : Set α) := hx.1
  have hr : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hxs
  obtain ⟨j, rfl⟩ := hr
  have hnot : ¬ j.1 < k + 1 := fun hlt ↦ hx.2 ⟨j, hlt, rfl⟩
  have hlt : (⟨k, hk⟩ : Fin s.card) < j := by
    change k < j.1
    omega
  exact (s.orderEmbOfFin rfl).strictMono hlt

theorem orderPrefix_mono {s : Finset α} {a b : ℕ} (hab : a ≤ b) :
    orderPrefix s a ⊆ orderPrefix s b :=
  fun _ ⟨i, hi, heq⟩ ↦ ⟨i, Nat.lt_of_lt_of_le hi hab, heq⟩

end OxleyAndPrefixes

end Papers.arxiv_2408_03719
