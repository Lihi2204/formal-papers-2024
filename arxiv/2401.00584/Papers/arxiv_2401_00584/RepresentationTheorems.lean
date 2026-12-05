/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.LebesgueDecomp
public import PaperLib.Analysis.UnboundedOperator.LinearRelation
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Representation Theorems for Semibounded Forms

Relation shifts, symmetry, semiboundedness, and self-adjointness on `Submodule ℂ (H × H)`,
self-adjointness and nonnegativity of `Q^* Q^{**}`, orthogonal operator parts `A_reg`,
the Arendt–ter Elst representation theorem (`Theorem thm1`), and the first
representation theorem for closed forms (`Corollary friedr`).

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.relShiftAdd`, `relShiftSub`, `IsSymmRel`, `IsSelfAdjointRel`,
  `RelHasLowerBound`, `RelIsNonneg`: shift and semiboundedness API for linear relations.
* `Papers.arxiv_2401_00584.isSelfAdjointRel_topologicalClosure_relComp_adjoint`:
  `Q^* Q^{**}` is a nonnegative self-adjoint relation.
* `Papers.arxiv_2401_00584.relOpPart`: orthogonal operator part `A_reg` on `↥A.relIndetᗮ`.
* `Papers.arxiv_2401_00584.symFormRel`, `extFormRel`, `thm1_partA`, `thm1_partB`,
  `thm1_partC`, `friedrichs_rep_theorem`: `Theorem thm1` and `Corollary friedr`.

## Source correspondence

Corresponds to Section 6 of `arXiv:2401.00584` (`main.tex:1665-1929`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace Papers.arxiv_2401_00584

section RepresentationTheorems

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Relation shifts, symmetry, semiboundedness, and self-adjointness -/

/-- The shifted linear relation `S + c = {(φ, φ' + c φ) | (φ, φ') ∈ S}`. -/
def relShiftAdd (S : Submodule ℂ (H × H)) (c : ℝ) : Submodule ℂ (H × H) where
  carrier := {p : H × H | (p.1, p.2 - (c : ℂ) • p.1) ∈ S}
  zero_mem' := show ((0 : H), (0 : H) - (c : ℂ) • 0) ∈ S from by
    rw [smul_zero, sub_zero]
    exact S.zero_mem
  add_mem' := fun {p q} hp hq ↦ by
    have h : (p.1 + q.1, (p.2 - (c : ℂ) • p.1) + (q.2 - (c : ℂ) • q.1)) ∈ S := S.add_mem hp hq
    have h2 : (p.2 - (c : ℂ) • p.1) + (q.2 - (c : ℂ) • q.1) =
        (p + q).2 - (c : ℂ) • (p + q).1 := by
      simp only [Prod.snd_add, Prod.fst_add, smul_add]; abel
    change ((p + q).1, (p + q).2 - (c : ℂ) • (p + q).1) ∈ S
    rw [← h2]
    exact h
  smul_mem' := fun a {p} hp ↦ by
    have h : (a • p.1, a • (p.2 - (c : ℂ) • p.1)) ∈ S := S.smul_mem a hp
    have h2 : a • (p.2 - (c : ℂ) • p.1) = (a • p).2 - (c : ℂ) • (a • p).1 := by
      change a • (p.2 - (c : ℂ) • p.1) = a • p.2 - (c : ℂ) • (a • p.1)
      rw [smul_sub, smul_comm a (c : ℂ)]
    change ((a • p).1, (a • p).2 - (c : ℂ) • (a • p).1) ∈ S
    rw [← h2]
    exact h

/-- The negatively shifted linear relation `S - c = {(φ, φ' - c φ) | (φ, φ') ∈ S}`. -/
def relShiftSub (S : Submodule ℂ (H × H)) (c : ℝ) : Submodule ℂ (H × H) :=
  relShiftAdd S (-c)

@[simp]
theorem mem_relShiftAdd {S : Submodule ℂ (H × H)} {c : ℝ} {p : H × H} :
    p ∈ relShiftAdd S c ↔ (p.1, p.2 - (c : ℂ) • p.1) ∈ S :=
  Iff.rfl

@[simp]
theorem mem_relShiftSub {S : Submodule ℂ (H × H)} {c : ℝ} {p : H × H} :
    p ∈ relShiftSub S c ↔ (p.1, p.2 + (c : ℂ) • p.1) ∈ S := by
  simp [relShiftSub, sub_neg_eq_add]

theorem mk_add_smul_mem_relShiftAdd {S : Submodule ℂ (H × H)} (c : ℝ) {φ φ' : H}
    (h : (φ, φ') ∈ S) : (φ, φ' + (c : ℂ) • φ) ∈ relShiftAdd S c := by
  simpa [mem_relShiftAdd] using h

@[simp]
theorem relShiftAdd_zero (S : Submodule ℂ (H × H)) : relShiftAdd S 0 = S := by
  ext p; simp [mem_relShiftAdd]

@[simp]
theorem relShiftSub_zero (S : Submodule ℂ (H × H)) : relShiftSub S 0 = S := by
  simp [relShiftSub]

theorem relShiftAdd_relShiftAdd (S : Submodule ℂ (H × H)) (a b : ℝ) :
    relShiftAdd (relShiftAdd S a) b = relShiftAdd S (a + b) := by
  ext p
  simp only [mem_relShiftAdd, Complex.ofReal_add, add_smul]
  rw [sub_sub, add_comm]

@[simp]
theorem relShiftSub_relShiftAdd (S : Submodule ℂ (H × H)) (c : ℝ) :
    relShiftSub (relShiftAdd S c) c = S := by
  rw [relShiftSub, relShiftAdd_relShiftAdd, add_neg_cancel, relShiftAdd_zero]

@[simp]
theorem relShiftAdd_relShiftSub (S : Submodule ℂ (H × H)) (c : ℝ) :
    relShiftAdd (relShiftSub S c) c = S := by
  rw [relShiftSub, relShiftAdd_relShiftAdd, neg_add_cancel, relShiftAdd_zero]

@[simp]
theorem relDom_relShiftAdd (S : Submodule ℂ (H × H)) (c : ℝ) :
    (relShiftAdd S c).relDom = S.relDom := by
  ext x
  simp only [Submodule.mem_relDom, mem_relShiftAdd]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y - (c : ℂ) • x, hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y + (c : ℂ) • x, by simpa using hy⟩⟩

@[simp]
theorem relDom_relShiftSub (S : Submodule ℂ (H × H)) (c : ℝ) :
    (relShiftSub S c).relDom = S.relDom :=
  relDom_relShiftAdd S (-c)

@[simp]
theorem relIndet_relShiftAdd (S : Submodule ℂ (H × H)) (c : ℝ) :
    (relShiftAdd S c).relIndet = S.relIndet := by
  ext y
  simp only [Submodule.mem_relIndet, mem_relShiftAdd, smul_zero, sub_zero]

@[simp]
theorem relIndet_relShiftSub (S : Submodule ℂ (H × H)) (c : ℝ) :
    (relShiftSub S c).relIndet = S.relIndet :=
  relIndet_relShiftAdd S (-c)

theorem relShiftAdd_mono {S₁ S₂ : Submodule ℂ (H × H)} (h : S₁ ≤ S₂) (c : ℝ) :
    relShiftAdd S₁ c ≤ relShiftAdd S₂ c := fun _ hp ↦ h hp

theorem relShiftAdd_le_relShiftAdd_iff {S₁ S₂ : Submodule ℂ (H × H)} (c : ℝ) :
    relShiftAdd S₁ c ≤ relShiftAdd S₂ c ↔ S₁ ≤ S₂ :=
  ⟨fun h ↦ by
      have h' := relShiftAdd_mono h (-c)
      rwa [relShiftAdd_relShiftAdd, add_neg_cancel, relShiftAdd_zero,
        relShiftAdd_relShiftAdd, add_neg_cancel, relShiftAdd_zero] at h',
    fun h ↦ relShiftAdd_mono h c⟩

@[simp]
theorem relShiftAdd_adjoint (S : Submodule ℂ (H × H)) (c : ℝ) :
    (relShiftAdd S c).adjoint = relShiftAdd S.adjoint c := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_adjoint_iff, mem_relShiftAdd]
  constructor
  · intro H a b hab
    have h := H a (b + (c : ℂ) • a) (by simpa using hab)
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal] at h
    rw [inner_sub_right, inner_smul_right]
    linear_combination h
  · intro H a b hab
    have h := H a (b - (c : ℂ) • a) hab
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
      inner_sub_right, inner_smul_right] at h
    linear_combination h

/-- Symmetry of a linear relation `S ≤ S.adjoint`. -/
def IsSymmRel (S : Submodule ℂ (H × H)) : Prop :=
  S ≤ S.adjoint

theorem isSymmRel_def (S : Submodule ℂ (H × H)) : IsSymmRel S ↔ S ≤ S.adjoint := Iff.rfl

/-- Self-adjointness of a linear relation `A = A.adjoint`. -/
def IsSelfAdjointRel (A : Submodule ℂ (H × H)) : Prop :=
  A = A.adjoint

theorem isSelfAdjointRel_def (A : Submodule ℂ (H × H)) :
    IsSelfAdjointRel A ↔ A = A.adjoint := Iff.rfl

theorem IsSelfAdjointRel.isSymmRel {A : Submodule ℂ (H × H)} (hA : IsSelfAdjointRel A) :
    IsSymmRel A :=
  hA.le

theorem IsSelfAdjointRel.eq_of_le {A B : Submodule ℂ (H × H)}
    (hA : IsSelfAdjointRel A) (hB : IsSelfAdjointRel B) (hAB : A ≤ B) : A = B := by
  refine le_antisymm hAB ?_
  calc B = B.adjoint := hB
    _ ≤ A.adjoint := Submodule.adjoint_antitone hAB
    _ = A := hA.symm

theorem isSymmRel_relShiftAdd_iff (S : Submodule ℂ (H × H)) (c : ℝ) :
    IsSymmRel (relShiftAdd S c) ↔ IsSymmRel S := by
  rw [isSymmRel_def, isSymmRel_def, relShiftAdd_adjoint, relShiftAdd_le_relShiftAdd_iff]

theorem isSelfAdjointRel_relShiftAdd_iff (S : Submodule ℂ (H × H)) (c : ℝ) :
    IsSelfAdjointRel (relShiftAdd S c) ↔ IsSelfAdjointRel S := by
  rw [isSelfAdjointRel_def, isSelfAdjointRel_def, relShiftAdd_adjoint]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (fun R ↦ relShiftAdd R c) h⟩
  have h' := congrArg (fun R ↦ relShiftAdd R (-c)) h
  rwa [relShiftAdd_relShiftAdd, add_neg_cancel, relShiftAdd_zero,
    relShiftAdd_relShiftAdd, add_neg_cancel, relShiftAdd_zero] at h'

theorem isSelfAdjointRel_relShiftSub_iff (S : Submodule ℂ (H × H)) (c : ℝ) :
    IsSelfAdjointRel (relShiftSub S c) ↔ IsSelfAdjointRel S :=
  isSelfAdjointRel_relShiftAdd_iff S (-c)

/-- Lower bound `γ` for a linear relation `S`: for all `(φ, φ') ∈ S`, `⟪φ, φ'⟫_ℂ` is real and
at least `γ * ‖φ‖²`. -/
def RelHasLowerBound (S : Submodule ℂ (H × H)) (γ : ℝ) : Prop :=
  ∀ p ∈ S, (⟪p.1, p.2⟫_ℂ).im = 0 ∧ γ * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re

theorem relHasLowerBound_def (S : Submodule ℂ (H × H)) (γ : ℝ) :
    RelHasLowerBound S γ ↔
      ∀ p ∈ S, (⟪p.1, p.2⟫_ℂ).im = 0 ∧ γ * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re :=
  Iff.rfl

theorem RelHasLowerBound.mono {S : Submodule ℂ (H × H)} {γ₁ γ₂ : ℝ}
    (h : RelHasLowerBound S γ₁) (hle : γ₂ ≤ γ₁) : RelHasLowerBound S γ₂ := fun p hp ↦
  ⟨(h p hp).1, le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (h p hp).2⟩

theorem RelHasLowerBound.of_le {S₁ S₂ : Submodule ℂ (H × H)} {γ : ℝ}
    (h : RelHasLowerBound S₂ γ) (hsub : S₁ ≤ S₂) : RelHasLowerBound S₁ γ := fun p hp ↦
  h p (hsub hp)

theorem IsSymmRel.im_inner_eq_zero {S : Submodule ℂ (H × H)} (hS : IsSymmRel S)
    {p : H × H} (hp : p ∈ S) : (⟪p.1, p.2⟫_ℂ).im = 0 := by
  have hadj := (Submodule.mem_adjoint_iff S p).mp (hS hp) p.1 p.2 hp
  have him := congrArg Complex.im (sub_eq_zero.mp hadj)
  rw [← inner_conj_symm (𝕜 := ℂ) p.2 p.1, Complex.conj_im] at him
  linarith

theorem RelHasLowerBound.isSymmRel {S : Submodule ℂ (H × H)} {γ : ℝ}
    (h : RelHasLowerBound S γ) : IsSymmRel S := by
  intro p hp
  rw [Submodule.mem_adjoint_iff]
  intro a b hab
  have hre : ∀ q ∈ S, (⟪q.1, q.2⟫_ℂ).im = 0 := fun q hq ↦ (h q hq).1
  have h1 := hre (a + p.1, b + p.2) (S.add_mem hab hp)
  have h2 := hre (a + I • p.1, b + I • p.2) (S.add_mem hab (S.smul_mem I hp))
  have ha := hre (a, b) hab
  have hp0 := hre p hp
  have he1 : ⟪a + p.1, b + p.2⟫_ℂ =
      ⟪a, b⟫_ℂ + ⟪a, p.2⟫_ℂ + ⟪p.1, b⟫_ℂ + ⟪p.1, p.2⟫_ℂ := by
    simp only [inner_add_left, inner_add_right]; ring
  have he2 : ⟪a + I • p.1, b + I • p.2⟫_ℂ =
      ⟪a, b⟫_ℂ + I * ⟪a, p.2⟫_ℂ - I * ⟪p.1, b⟫_ℂ + ⟪p.1, p.2⟫_ℂ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he1, Complex.add_im, Complex.add_im, Complex.add_im, ha, hp0, zero_add, add_zero] at h1
  rw [he2, Complex.add_im, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, ha, hp0] at h2
  have hre_eq : (⟪b, p.1⟫_ℂ).re = (⟪a, p.2⟫_ℂ).re := by
    rw [← inner_conj_symm (𝕜 := ℂ) b p.1, Complex.conj_re]
    linarith
  have him_eq : (⟪b, p.1⟫_ℂ).im = (⟪a, p.2⟫_ℂ).im := by
    rw [← inner_conj_symm (𝕜 := ℂ) b p.1, Complex.conj_im]
    linarith
  exact sub_eq_zero.mpr (Complex.ext hre_eq him_eq)

theorem relHasLowerBound_relShiftAdd_iff (S : Submodule ℂ (H × H)) (c γ : ℝ) :
    RelHasLowerBound (relShiftAdd S c) γ ↔ RelHasLowerBound S (γ - c) := by
  constructor
  · intro h p hp
    have h1 := h (p.1, p.2 + (c : ℂ) • p.1) (mk_add_smul_mem_relShiftAdd c hp)
    have him : (⟪p.1, p.1⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) p.1
    have hre : (⟪p.1, p.1⟫_ℂ).re = ‖p.1‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) p.1
    rw [inner_add_right, inner_smul_right, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, him, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hre] at h1
    refine ⟨by linarith, by nlinarith⟩
  · intro h p hp
    have h1 := h (p.1, p.2 - (c : ℂ) • p.1) hp
    have him : (⟪p.1, p.1⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) p.1
    have hre : (⟪p.1, p.1⟫_ℂ).re = ‖p.1‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) p.1
    rw [inner_sub_right, inner_smul_right, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, him, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hre] at h1
    refine ⟨by linarith, by nlinarith⟩

theorem relHasLowerBound_relShiftSub_iff (S : Submodule ℂ (H × H)) (c γ : ℝ) :
    RelHasLowerBound (relShiftSub S c) γ ↔ RelHasLowerBound S (γ + c) := by
  simpa [relShiftSub, sub_neg_eq_add] using relHasLowerBound_relShiftAdd_iff S (-c) γ

/-- Nonnegativity of a linear relation (`RelHasLowerBound S 0`). -/
def RelIsNonneg (S : Submodule ℂ (H × H)) : Prop :=
  RelHasLowerBound S 0

theorem relIsNonneg_def (S : Submodule ℂ (H × H)) :
    RelIsNonneg S ↔ RelHasLowerBound S 0 := Iff.rfl

/-! ### Self-adjointness and nonnegativity of `Q^* Q^{**}` -/

private lemma relHasLowerBound_relComp_adjoint_aux {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : Submodule ℂ (H × K)) :
    RelIsNonneg (T.relComp T.adjoint) := by
  rintro ⟨φ, φ'⟩ hmem
  obtain ⟨g, hφg, hgφ'⟩ := Submodule.mem_relComp.mp hmem
  have hadj := (Submodule.mem_adjoint_iff T (g, φ')).mp hgφ' φ g hφg
  have hinner : ⟪φ, φ'⟫_ℂ = ⟪g, g⟫_ℂ := (sub_eq_zero.mp hadj).symm
  have him : (⟪g, g⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) g
  have hre : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
  rw [hinner, him, hre, zero_mul]
  exact ⟨rfl, sq_nonneg _⟩

theorem relIsNonneg_relComp_adjoint {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    RelIsNonneg (Q.graph.relComp Q.graph.adjoint) :=
  relHasLowerBound_relComp_adjoint_aux Q.graph

theorem relIsNonneg_topologicalClosure_relComp_adjoint {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    RelIsNonneg (Q.graph.topologicalClosure.relComp Q.graph.adjoint) := by
  have hsub : Q.graph.topologicalClosure.relComp Q.graph.adjoint ≤
      Q.graph.topologicalClosure.relComp Q.graph.topologicalClosure.adjoint := by
    rw [Submodule.adjoint_topologicalClosure]
  exact (relHasLowerBound_relComp_adjoint_aux Q.graph.topologicalClosure).of_le hsub

theorem surjective_add_one_relComp_topologicalClosure_adjoint [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : Submodule ℂ (H × K)) (φ : H) :
    ∃ u : H, (u, φ - u) ∈ T.topologicalClosure.relComp T.adjoint := by
  let e : WithLp 2 (H × K) ≃L[ℂ] H × K := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  let W₂ : Submodule ℂ (WithLp 2 (H × K)) :=
    T.topologicalClosure.comap e.toLinearMap
  have hW₂_closed : IsClosed (W₂ : Set (WithLp 2 (H × K))) :=
    T.isClosed_topologicalClosure.preimage e.continuous
  let : CompleteSpace ↥W₂ := hW₂_closed.completeSpace_coe
  let L : ↥W₂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun w ↦ ⟪φ, (w : WithLp 2 (H × K)).fst⟫_ℂ
          map_add' := fun w₁ w₂ ↦ by simp [inner_add_right]
          map_smul' := fun c w ↦ by simp [inner_smul_right] }
      cont := continuous_const.inner
        (continuous_fst.comp (e.continuous.comp continuous_subtype_val)) }
  let v : ↥W₂ := (InnerProductSpace.toDual ℂ ↥W₂).symm L
  have hv_mem :
      ((v : WithLp 2 (H × K)).fst, (v : WithLp 2 (H × K)).snd) ∈ T.topologicalClosure :=
    v.2
  let u : H := (v : WithLp 2 (H × K)).fst
  let g : K := (v : WithLp 2 (H × K)).snd
  have hg_adj : (g, φ - u) ∈ T.adjoint := by
    rw [Submodule.mem_adjoint_iff]
    intro ψ h hψ
    let w : ↥W₂ := ⟨WithLp.toLp 2 (ψ, h), Submodule.le_topologicalClosure T hψ⟩
    have hw_dual := congrArg (fun f ↦ f w) ((InnerProductSpace.toDual ℂ ↥W₂).apply_symm_apply L)
    have hw_eq : ⟪v, w⟫_ℂ = ⟪φ, ψ⟫_ℂ := hw_dual
    rw [Submodule.coe_inner, WithLp.prod_inner_apply] at hw_eq
    have hconj := congrArg (starRingEnd ℂ) hw_eq
    simp only [map_add, inner_conj_symm] at hconj
    change ⟪ψ, u⟫_ℂ + ⟪h, g⟫_ℂ = ⟪ψ, φ⟫_ℂ at hconj
    rw [inner_sub_right]
    linear_combination hconj
  exact ⟨u, Submodule.mem_relComp.mpr ⟨g, hv_mem, hg_adj⟩⟩

theorem isSelfAdjointRel_of_isSymmRel_of_surjective_add_one {A : Submodule ℂ (H × H)}
    (hsym : IsSymmRel A) (hsurj : ∀ φ : H, ∃ u : H, (u, φ - u) ∈ A) :
    IsSelfAdjointRel A := by
  refine le_antisymm hsym fun ⟨x, y⟩ hxy ↦ ?_
  obtain ⟨u, hu⟩ := hsurj (x + y)
  have hu_adj : (u, (x + y) - u) ∈ A.adjoint := hsym hu
  have hdiff : (x - u, -(x - u)) ∈ A.adjoint := by
    have h := A.adjoint.sub_mem hxy hu_adj
    convert h using 1
    exact Prod.ext (by simp) (by simp; abel)
  obtain ⟨a, ha⟩ := hsurj (x - u)
  have horth : ⟪(x - u), (x - u)⟫_ℂ = 0 := by
    have hmem := (Submodule.mem_adjoint_iff A (x - u, -(x - u))).mp hdiff a ((x - u) - a) ha
    rw [inner_sub_left, inner_neg_right] at hmem
    linear_combination hmem
  have hxu : x = u := sub_eq_zero.mp (inner_self_eq_zero.mp horth)
  rw [← hxu] at hu
  simpa using hu

/-- For any `Q : H →ₗ.[ℂ] K` between Hilbert spaces, `Q^* Q^{**}` is a nonnegative self-adjoint
relation (`main.tex:2043-2044`). -/
theorem isSelfAdjointRel_topologicalClosure_relComp_adjoint [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) :
    IsSelfAdjointRel (Q.graph.topologicalClosure.relComp Q.graph.adjoint) :=
  isSelfAdjointRel_of_isSymmRel_of_surjective_add_one
    (relIsNonneg_topologicalClosure_relComp_adjoint Q).isSymmRel
    (surjective_add_one_relComp_topologicalClosure_adjoint Q.graph)

theorem relIndet_relComp_adjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) :
    (Q.graph.relComp Q.graph.adjoint).relIndet = Q.domainᗮ := by
  ext φ'
  simp only [Submodule.mem_relIndet, Submodule.mem_relComp, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨g, h0g, hgφ'⟩ ψ hψ
    have hg0 : g = 0 := by
      obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp h0g
      have hz0 : (z : H) = 0 := hz1
      have hz_eq : z = 0 := Subtype.ext hz0
      have hg' : Q z = g := hz2
      rw [← hg', hz_eq, Q.map_zero]
    rw [hg0] at hgφ'
    have h := (Submodule.mem_adjoint_iff Q.graph (0, φ')).mp hgφ' ψ (Q ⟨ψ, hψ⟩)
      ((LinearPMap.mem_graph_iff Q).mpr ⟨⟨ψ, hψ⟩, rfl, rfl⟩)
    simpa [inner_zero_right, zero_sub, neg_eq_zero] using h
  · intro hφ'
    refine ⟨0, Q.graph.zero_mem, ?_⟩
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hab
    have hz1' : (z : H) = a := hz1
    have haz : a ∈ Q.domain := hz1' ▸ z.2
    rw [inner_zero_right, zero_sub, neg_eq_zero, ← hφ' a haz]

theorem relIndet_topologicalClosure_relComp_adjoint [CompleteSpace H] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) :
    (Q.graph.topologicalClosure.relComp Q.graph.adjoint).relIndet = Q.domainᗮ := by
  ext φ'
  simp only [Submodule.mem_relIndet, Submodule.mem_relComp, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨g, h0g, hgφ'⟩ ψ hψ
    have hg1 : g ∈ Q.graph.topologicalClosure.relIndet := Submodule.mem_relIndet.mpr h0g
    rw [Submodule.relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint] at hg1
    have hg2 : g ∈ Q.graph.adjoint.relDom := Submodule.mem_relDom.mpr ⟨φ', hgφ'⟩
    have hg0 : g = 0 := inner_self_eq_zero.mp (hg1 g hg2)
    rw [hg0] at hgφ'
    have h := (Submodule.mem_adjoint_iff Q.graph (0, φ')).mp hgφ' ψ (Q ⟨ψ, hψ⟩)
      ((LinearPMap.mem_graph_iff Q).mpr ⟨⟨ψ, hψ⟩, rfl, rfl⟩)
    simpa [inner_zero_right, zero_sub, neg_eq_zero] using h
  · intro hφ'
    refine ⟨0, Q.graph.topologicalClosure.zero_mem, ?_⟩
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hab
    have hz1' : (z : H) = a := hz1
    have haz : a ∈ Q.domain := hz1' ▸ z.2
    rw [inner_zero_right, zero_sub, neg_eq_zero, ← hφ' a haz]

/-! ### Orthogonal operator part `A_reg` of a self-adjoint relation -/

theorem isClosed_relIndet_of_isSelfAdjointRel {A : Submodule ℂ (H × H)}
    (hA : IsSelfAdjointRel A) : IsClosed (A.relIndet : Set H) := by
  have hcl : IsClosed (A : Set (H × H)) := by rw [hA]; exact A.isClosed_adjoint
  exact Submodule.isClosed_relIndet_of_isClosed hcl

lemma existsUnique_relOpPart [CompleteSpace H] {A : Submodule ℂ (H × H)}
    (hA : IsSelfAdjointRel A) {φ : H} (hφ : φ ∈ A.relDom) :
    ∃! y : ↥A.relIndetᗮ, (φ, (y : H)) ∈ A := by
  have hcl : IsClosed (A.relIndet : Set H) := isClosed_relIndet_of_isSelfAdjointRel hA
  let : CompleteSpace ↥A.relIndet := hcl.completeSpace_coe
  have : A.relIndet.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  obtain ⟨y₀, hy₀⟩ := Submodule.mem_relDom.mp hφ
  let P := A.relIndet.starProjection
  have hPy : (0, P y₀) ∈ A :=
    Submodule.relZeroIndet_le_of_relIndet_le (le_rfl : A.relIndet ≤ A.relIndet)
      ((Submodule.mem_relZeroIndet A.relIndet (0, P y₀)).mpr
        ⟨rfl, A.relIndet.starProjection_apply_mem y₀⟩)
  refine ⟨⟨y₀ - P y₀, A.relIndet.sub_starProjection_mem_orthogonal y₀⟩, ?_, ?_⟩
  · simpa using A.sub_mem hy₀ hPy
  · rintro ⟨y₁, hy₁⟩ h1
    have hdiff : (0, y₁ - (y₀ - P y₀)) ∈ A := by
      simpa using A.sub_mem h1 (A.sub_mem hy₀ hPy)
    have h0 : y₁ - (y₀ - P y₀) = 0 := inner_self_eq_zero.mp <|
      (A.relIndetᗮ.sub_mem hy₁ (A.relIndet.sub_starProjection_mem_orthogonal y₀))
        (y₁ - (y₀ - P y₀)) (Submodule.mem_relIndet.mpr hdiff)
    exact Subtype.ext (sub_eq_zero.mp h0)

/-- The orthogonal operator part `A_reg` (`\tilde A_reg`) of a self-adjoint relation `A` in `H`,
acting as an unbounded self-adjoint operator on the Hilbert space `↥A.relIndetᗮ`
(`main.tex:1866-1879`, `1930-1931`). -/
@[expose]
def relOpPart [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A) :
    ↥A.relIndetᗮ →ₗ.[ℂ] ↥A.relIndetᗮ where
  domain := A.relDom.comap A.relIndetᗮ.subtype
  toFun :=
    { toFun := fun x ↦ Classical.choose (existsUnique_relOpPart hA x.2)
      map_add' := fun x y ↦ by
        have hx := (Classical.choose_spec (existsUnique_relOpPart hA x.2)).1
        have hy := (Classical.choose_spec (existsUnique_relOpPart hA y.2)).1
        have hsum : ((x + y : A.relDom.comap A.relIndetᗮ.subtype) : H) = (x : H) + (y : H) := rfl
        have hmem : (((x + y : A.relDom.comap A.relIndetᗮ.subtype) : H),
            ((Classical.choose (existsUnique_relOpPart hA x.2) +
              Classical.choose (existsUnique_relOpPart hA y.2) : ↥A.relIndetᗮ) : H)) ∈ A := by
          rw [hsum]
          exact A.add_mem hx hy
        exact ((Classical.choose_spec (existsUnique_relOpPart hA (x + y).2)).2 _ hmem).symm
      map_smul' := fun c x ↦ by
        have hx := (Classical.choose_spec (existsUnique_relOpPart hA x.2)).1
        have hsmul : ((c • x : A.relDom.comap A.relIndetᗮ.subtype) : H) = c • (x : H) := rfl
        have hmem : (((c • x : A.relDom.comap A.relIndetᗮ.subtype) : H),
            ((c • Classical.choose (existsUnique_relOpPart hA x.2) : ↥A.relIndetᗮ) : H)) ∈ A := by
          rw [hsmul]
          exact A.smul_mem c hx
        exact ((Classical.choose_spec (existsUnique_relOpPart hA (c • x).2)).2 _ hmem).symm }

@[simp]
theorem relOpPart_domain [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A) :
    (relOpPart A hA).domain = A.relDom.comap A.relIndetᗮ.subtype :=
  rfl

theorem relOpPart_mem [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A)
    (x : (relOpPart A hA).domain) :
    ((x : H), ((relOpPart A hA x : ↥A.relIndetᗮ) : H)) ∈ A :=
  (Classical.choose_spec (existsUnique_relOpPart hA x.2)).1

theorem mem_relOpPart_iff [CompleteSpace H] {A : Submodule ℂ (H × H)} (hA : IsSelfAdjointRel A)
    {x : (relOpPart A hA).domain} {y : ↥A.relIndetᗮ} :
    relOpPart A hA x = y ↔ ((x : H), (y : H)) ∈ A := by
  constructor
  · rintro rfl; exact relOpPart_mem A hA x
  · intro h
    exact (Classical.choose_spec (existsUnique_relOpPart hA x.2)).2 y h |>.symm

theorem relDom_le_orthogonal_relIndet [CompleteSpace H] {A : Submodule ℂ (H × H)}
    (hA : IsSelfAdjointRel A) :
    A.relDom ≤ A.relIndetᗮ := by
  have h : A.relDom.topologicalClosure = A.relIndetᗮ := by
    calc A.relDom.topologicalClosure = A.adjoint.relIndetᗮ :=
          Submodule.topologicalClosure_relDom_eq_orthogonal_relIndet_adjoint A
      _ = A.relIndetᗮ := by rw [← hA]
  rw [← h]
  exact Submodule.le_topologicalClosure _

theorem mem_relOpPart_domain_iff [CompleteSpace H] {A : Submodule ℂ (H × H)}
    (hA : IsSelfAdjointRel A) (x : ↥A.relIndetᗮ) :
    x ∈ (relOpPart A hA).domain ↔ (x : H) ∈ A.relDom :=
  Iff.rfl

theorem relOpPart_inner_eq [CompleteSpace H] {A : Submodule ℂ (H × H)} (hA : IsSelfAdjointRel A)
    {φ φ' : H} (hφ : (φ, φ') ∈ A) {ψ : ↥A.relIndetᗮ} :
    ⟪(ψ : H), ((relOpPart A hA ⟨⟨φ, relDom_le_orthogonal_relIndet hA
        (Submodule.mem_relDom.mpr ⟨φ', hφ⟩)⟩,
        Submodule.mem_relDom.mpr ⟨φ', hφ⟩⟩ : ↥A.relIndetᗮ) : H)⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ := by
  let x : (relOpPart A hA).domain :=
    ⟨⟨φ, relDom_le_orthogonal_relIndet hA (Submodule.mem_relDom.mpr ⟨φ', hφ⟩)⟩,
      Submodule.mem_relDom.mpr ⟨φ', hφ⟩⟩
  have hsub_pair : (0, ((relOpPart A hA x : ↥A.relIndetᗮ) : H) - φ') ∈ A := by
    have h := A.sub_mem (relOpPart_mem A hA x) hφ
    change (φ - φ, ((relOpPart A hA x : ↥A.relIndetᗮ) : H) - φ') ∈ A at h
    rwa [sub_self] at h
  have horth : ⟪(ψ : H), ((relOpPart A hA x : ↥A.relIndetᗮ) : H) - φ'⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]
    exact ψ.2 _ (Submodule.mem_relIndet.mpr hsub_pair)
  rw [inner_sub_right] at horth
  exact sub_eq_zero.mp horth

theorem isSelfAdjoint_relOpPart [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) :
    IsSelfAdjoint (relOpPart A hA) := by
  have hcl : IsClosed (A.relIndetᗮ : Set H) := A.relIndet.isClosed_orthogonal
  let : CompleteSpace ↥A.relIndetᗮ := hcl.completeSpace_coe
  have hsym : (relOpPart A hA).IsFormalAdjoint (relOpPart A hA) := by
    intro x y
    have hx := relOpPart_mem A hA x
    have hy := relOpPart_mem A hA y
    have hadj : ((y : H), ((relOpPart A hA y : ↥A.relIndetᗮ) : H)) ∈ A.adjoint := hA.le hy
    have h0 := (Submodule.mem_adjoint_iff A _).mp hadj (x : H) _ hx
    exact sub_eq_zero.mp h0
  have hdense : Dense ((relOpPart A hA).domain : Set ↥A.relIndetᗮ) := by
    intro u
    have hu_cl : (u : H) ∈ closure (A.relDom : Set H) := by
      rw [← Submodule.topologicalClosure_coe,
        Submodule.topologicalClosure_relDom_eq_orthogonal_relIndet_adjoint, ← hA]
      exact u.2
    obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hu_cl
    refine mem_closure_of_tendsto (f := fun n ↦ ⟨v n, relDom_le_orthogonal_relIndet hA (hv n)⟩)
      (tendsto_subtype_rng.mpr hvlim) (Eventually.of_forall fun n ↦ hv n)
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hdense)
  have hmem_A : ∀ (u : (relOpPart A hA)†.domain),
      ((u : H), (((relOpPart A hA)† u : ↥A.relIndetᗮ) : H)) ∈ A := fun u ↦ by
    have huv_adj : ((u : H), (((relOpPart A hA)† u : ↥A.relIndetᗮ) : H)) ∈ A.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro φ φ' hφ
      have hφ_dom : φ ∈ A.relDom := Submodule.mem_relDom.mpr ⟨φ', hφ⟩
      let φ₀ : (relOpPart A hA).domain := ⟨⟨φ, relDom_le_orthogonal_relIndet hA hφ_dom⟩, hφ_dom⟩
      have hadj := LinearPMap.adjoint_isFormalAdjoint hdense u φ₀
      have hreg := relOpPart_inner_eq hA hφ (ψ := (u : ↥A.relIndetᗮ))
      have h1 : ⟪(((relOpPart A hA)† u : ↥A.relIndetᗮ) : H), φ⟫_ℂ =
          ⟪(u : H), ((relOpPart A hA φ₀ : ↥A.relIndetᗮ) : H)⟫_ℂ := hadj
      rw [hreg] at h1
      have h2 := congrArg (starRingEnd ℂ) h1
      simp only [inner_conj_symm] at h2
      exact sub_eq_zero.mpr h2.symm
    exact (SetLike.ext_iff.mp hA _).mpr huv_adj
  refine ⟨fun u hu ↦ Submodule.mem_relDom.mpr ⟨_, hmem_A ⟨u, hu⟩⟩, ?_⟩
  intro x y hxy
  have hmem := hmem_A x
  have hxy' : (x : H) = (y : H) := congrArg Subtype.val hxy
  rw [hxy'] at hmem
  exact ((mem_relOpPart_iff hA).mpr hmem).symm

theorem RelHasLowerBound.relOpPart [CompleteSpace H] {A : Submodule ℂ (H × H)}
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) :
    (relOpPart A hA).HasLowerBound γ := by
  rw [LinearPMap.hasLowerBound_def]
  intro x
  have hmem := relOpPart_mem A hA x
  simpa [RCLike.re_to_complex] using (hγ _ hmem).2

/-! ### `Theorem thm1`: Arendt–ter Elst representation theorem (`main.tex:1684-1879`) -/

/-- The maximal symmetric relation `S_t` associated with a form `t` (`Theorem thm1` (A)):
`(φ, φ') ∈ S_t` iff `φ ∈ t.domain` and `t[φ, ψ] = ⟪(ψ : H), φ'⟫_ℂ` for all `ψ ∈ t.domain`. -/
def symFormRel (t : SesquilinearForm H) : Submodule ℂ (H × H) where
  carrier := {p : H × H | ∃ hp : p.1 ∈ t.domain,
    ∀ ψ : t.domain, t.form ⟨p.1, hp⟩ ψ = ⟪(ψ : H), p.2⟫_ℂ}
  zero_mem' := ⟨t.domain.zero_mem, fun ψ ↦ by change t.form 0 ψ = ⟪(ψ : H), 0⟫_ℂ; simp⟩
  add_mem' := fun {p q} ⟨hp1, hp2⟩ ⟨hq1, hq2⟩ ↦ ⟨t.domain.add_mem hp1 hq1, fun ψ ↦ by
    have hsum : (⟨(p + q).1, t.domain.add_mem hp1 hq1⟩ : t.domain) =
        ⟨p.1, hp1⟩ + ⟨q.1, hq1⟩ := rfl
    rw [hsum, t.form.map_add, LinearMap.add_apply, hp2 ψ, hq2 ψ, Prod.snd_add, inner_add_right]⟩
  smul_mem' := fun a {p} ⟨hp1, hp2⟩ ↦ ⟨t.domain.smul_mem a hp1, fun ψ ↦ by
    have hsm : (⟨(a • p).1, t.domain.smul_mem a hp1⟩ : t.domain) = a • ⟨p.1, hp1⟩ := rfl
    rw [hsm, t.form.map_smul, LinearMap.smul_apply, smul_eq_mul, hp2 ψ,
      show (a • p).2 = a • p.2 from rfl, inner_smul_right]⟩

@[simp]
theorem mem_symFormRel {t : SesquilinearForm H} {p : H × H} :
    p ∈ symFormRel t ↔ ∃ hp : p.1 ∈ t.domain,
      ∀ ψ : t.domain, t.form ⟨p.1, hp⟩ ψ = ⟪(ψ : H), p.2⟫_ℂ :=
  Iff.rfl

/-- The self-adjoint relation `\tilde A_t` associated with a semibounded form `t`
(`Theorem thm1` (B)): `(φ, φ') ∈ \tilde A_t` iff there exists `φ_n ∈ t.domain`
such that `φ_n →_t φ` and `t[φ_n, ψ] → ⟪(ψ : H), φ'⟫_ℂ` for all `ψ ∈ t.domain`. -/
def extFormRel (t : SesquilinearForm H) (ht : t.IsSemibounded) :
    Submodule ℂ (H × H) where
  carrier := {p : H × H | ∃ φ : ℕ → t.domain, TendstoInForm t φ p.1 ∧
    ∀ ψ : t.domain, Tendsto (fun n ↦ t.form (φ n) ψ) atTop (𝓝 ⟪(ψ : H), p.2⟫_ℂ)}
  zero_mem' := ⟨fun _ ↦ 0, by
    rw [tendstoInForm_def]
    exact ⟨tendsto_const_nhds, by simp⟩,
    fun ψ ↦ by simp⟩
  add_mem' := fun {p q} ⟨φ₁, h1f, h1w⟩ ⟨φ₂, h2f, h2w⟩ ↦ by
    obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
    obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
    have h1' := (tendstoInForm_iff_tendsto_and_cauchySeq hQ.isRepresentingMap φ₁ p.1).mp h1f
    have h2' := (tendstoInForm_iff_tendsto_and_cauchySeq hQ.isRepresentingMap φ₂ q.1).mp h2f
    refine ⟨fun n ↦ φ₁ n + φ₂ n, ?_, fun ψ ↦ ?_⟩
    · rw [tendstoInForm_iff_tendsto_and_cauchySeq hQ.isRepresentingMap]
      refine ⟨h1'.1.add h2'.1, ?_⟩
      have hQsum : (fun n ↦ Q ⟨(φ₁ n + φ₂ n : t.domain).1,
          (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (φ₁ n + φ₂ n).2⟩) =
          (fun n ↦ Q ⟨(φ₁ n).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr
            (φ₁ n).2⟩ + Q ⟨(φ₂ n).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr
            (φ₂ n).2⟩) := funext fun n ↦ by
        rw [← Q.map_add]; congr 1
      rw [hQsum]
      exact h1'.2.add h2'.2
    · simp only [map_add, LinearMap.add_apply]
      simpa only [Prod.snd_add, inner_add_right] using (h1w ψ).add (h2w ψ)
  smul_mem' := fun a {p} ⟨φ₁, h1f, h1w⟩ ↦ by
    obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
    obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
    have h1' := (tendstoInForm_iff_tendsto_and_cauchySeq hQ.isRepresentingMap φ₁ p.1).mp h1f
    refine ⟨fun n ↦ a • φ₁ n, ?_, fun ψ ↦ ?_⟩
    · rw [tendstoInForm_iff_tendsto_and_cauchySeq hQ.isRepresentingMap]
      refine ⟨h1'.1.const_smul a, ?_⟩
      have hQsm : (fun n ↦ Q ⟨(a • φ₁ n : t.domain).1,
          (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr (a • φ₁ n).2⟩) =
          (fun n ↦ a • Q ⟨(φ₁ n).1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr
            (φ₁ n).2⟩) := funext fun n ↦ by
        rw [← Q.map_smul]; congr 1
      rw [hQsm]
      exact (uniformContinuous_const_smul a).comp_cauchySeq h1'.2
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hlim := (h1w ψ).const_mul a
      have heq_sm : a * ⟪(ψ : H), p.2⟫_ℂ = ⟪(ψ : H), (a • p).2⟫_ℂ := by
        rw [show (a • p).2 = a • p.2 from rfl, inner_smul_right]
      rwa [heq_sm] at hlim

@[simp]
theorem mem_extFormRel {t : SesquilinearForm H} {ht : t.IsSemibounded}
    {p : H × H} :
    p ∈ extFormRel t ht ↔ ∃ φ : ℕ → t.domain, TendstoInForm t φ p.1 ∧
      ∀ ψ : t.domain, Tendsto (fun n ↦ t.form (φ n) ψ) atTop (𝓝 ⟪(ψ : H), p.2⟫_ℂ) :=
  Iff.rfl

theorem symFormRel_le_extFormRel (t : SesquilinearForm H)
    (ht : t.IsSemibounded) : symFormRel t ≤ extFormRel t ht := by
  rintro ⟨φ, φ'⟩ hmem
  obtain ⟨hφ, hpair⟩ := mem_symFormRel.mp hmem
  refine mem_extFormRel.mpr ⟨fun _ ↦ ⟨φ, hφ⟩, ?_, fun ψ ↦ ?_⟩
  · rw [tendstoInForm_def]
    exact ⟨tendsto_const_nhds, by simp⟩
  · simpa only [hpair ψ] using tendsto_const_nhds

theorem symFormRel_eq_relShiftAdd {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    symFormRel t = relShiftAdd (Q.graph.relComp Q.graph.adjoint) c := by
  ext ⟨φ, φ'⟩
  simp only [mem_symFormRel, mem_relShiftAdd, Submodule.mem_relComp, LinearPMap.mem_graph_iff,
    Submodule.mem_adjoint_iff]
  constructor
  · rintro ⟨hφ, hpair⟩
    have hφQ : φ ∈ Q.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mpr hφ
    refine ⟨Q ⟨φ, hφQ⟩, ⟨⟨φ, hφQ⟩, rfl, rfl⟩, fun a b hab ↦ ?_⟩
    obtain ⟨ψ, rfl, rfl⟩ := hab
    have hψt : (ψ : H) ∈ t.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mp ψ.2
    have hform := hQ.form_eq ⟨φ, hφQ⟩ ψ
    have hp := hpair ⟨(ψ : H), hψt⟩
    change t.form ⟨φ, hφ⟩ ⟨(ψ : H), hψt⟩ =
      (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ + ⟪Q ψ, Q ⟨φ, hφQ⟩⟫_ℂ at hform
    rw [hp] at hform
    rw [inner_sub_right, inner_smul_right]
    linear_combination -hform
  · rintro ⟨g, ⟨⟨φ₀, h1, h2⟩, hadj⟩⟩
    have hφQ : φ ∈ Q.domain := h1 ▸ φ₀.2
    have hφt : φ ∈ t.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mp hφQ
    have hg : Q ⟨φ, hφQ⟩ = g := by
      have hsub : (⟨φ, hφQ⟩ : Q.domain) = φ₀ := Subtype.ext h1.symm
      rw [hsub, h2]
    refine ⟨hφt, fun ψ ↦ ?_⟩
    have hψQ : (ψ : H) ∈ Q.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mpr ψ.2
    have hform := hQ.form_eq ⟨φ, hφQ⟩ ⟨(ψ : H), hψQ⟩
    have hadj' := hadj (ψ : H) (Q ⟨(ψ : H), hψQ⟩) ⟨⟨(ψ : H), hψQ⟩, rfl, rfl⟩
    rw [← hg, inner_sub_right, inner_smul_right] at hadj'
    change t.form ⟨φ, hφt⟩ ψ =
      (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ + ⟪Q ⟨(ψ : H), hψQ⟩, Q ⟨φ, hφQ⟩⟫_ℂ at hform
    linear_combination hform + (sub_eq_zero.mp hadj')

theorem extFormRel_eq_relShiftAdd {t : SesquilinearForm H}
    (ht : t.IsSemibounded) {c : ℝ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    extFormRel t ht = relShiftAdd (Q.graph.topologicalClosure.relComp Q.graph.adjoint) c := by
  ext ⟨φ, φ'⟩
  simp only [mem_extFormRel, mem_relShiftAdd, Submodule.mem_relComp]
  constructor
  · rintro ⟨φn, hfn, hwn⟩
    have hfc := (tendstoInForm_iff_tendsto_and_cauchySeq hQ φn φ).mp hfn
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hfc.2
    refine ⟨g, mem_closure_iff_seq_limit.mpr ⟨fun n ↦ ((φn n : H),
        Q ⟨(φn n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩),
      fun n ↦ (LinearPMap.mem_graph_iff Q).mpr ⟨_, rfl, rfl⟩,
      hfc.1.prodMk_nhds hg⟩, ?_⟩
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    obtain ⟨ψ, rfl, rfl⟩ := (LinearPMap.mem_graph_iff Q).mp hab
    have hψt : (ψ : H) ∈ t.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mp ψ.2
    have hlim_rhs : Tendsto (fun n ↦ ⟪Q ψ, Q ⟨(φn n).1,
        (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩⟫_ℂ) atTop (𝓝 ⟪Q ψ, g⟫_ℂ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hg
    have hlim_lhs : Tendsto (fun n ↦ ⟪Q ψ, Q ⟨(φn n).1,
        (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩⟫_ℂ) atTop
        (𝓝 (⟪(ψ : H), φ'⟫_ℂ - (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ)) := by
      have heq : (fun n ↦ ⟪Q ψ, Q ⟨(φn n).1,
          (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩⟫_ℂ) =
          (fun n ↦ t.form (φn n) ⟨(ψ : H), hψt⟩ - (c : ℂ) * ⟪(ψ : H), (φn n : H)⟫_ℂ) :=
        funext fun n ↦ by
          have hf := hQ.form_eq ⟨(φn n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩ ψ
          change t.form (φn n) ⟨(ψ : H), hψt⟩ =
            (c : ℂ) * ⟪(ψ : H), (φn n : H)⟫_ℂ + ⟪Q ψ, _⟫_ℂ at hf
          linear_combination -hf
      rw [heq]
      exact (hwn ⟨(ψ : H), hψt⟩).sub (tendsto_const_nhds.mul
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hfc.1))
    have hres := tendsto_nhds_unique hlim_rhs hlim_lhs
    change ⟪Q ψ, g⟫_ℂ - ⟪(ψ : H), φ' - (c : ℂ) • φ⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right]
    linear_combination hres
  · rintro ⟨g, hmem_cl, hadj⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (hmem_cl : _ ∈ closure (Q.graph : Set (H × K)))
    choose φQ hQ1 hQ2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
    let φn : ℕ → t.domain := fun n ↦
      ⟨(φQ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (φQ n).2⟩
    have hlim1 : Tendsto (fun n ↦ (φn n : H)) atTop (𝓝 φ) :=
      (continuous_fst.continuousAt.tendsto.comp hlim).congr fun n ↦ (hQ1 n).symm
    have hlim2 : Tendsto (fun n ↦ Q (φQ n)) atTop (𝓝 g) :=
      (continuous_snd.continuousAt.tendsto.comp hlim).congr fun n ↦ (hQ2 n).symm
    have hlim2' : Tendsto (fun n ↦ Q ⟨(φn n).1,
        (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩) atTop (𝓝 g) := by
      simpa [φn] using hlim2
    refine ⟨φn, (tendstoInForm_iff_tendsto_and_cauchySeq hQ φn φ).mpr
      ⟨hlim1, hlim2'.cauchySeq⟩, fun ψ ↦ ?_⟩
    have hψQ : (ψ : H) ∈ Q.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mpr ψ.2
    have hform : (fun n ↦ t.form (φn n) ψ) = fun n ↦
        (c : ℂ) * ⟪(ψ : H), (φn n : H)⟫_ℂ +
          ⟪Q ⟨(ψ : H), hψQ⟩, Q ⟨(φn n).1,
            (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩⟫_ℂ :=
      funext fun n ↦ by
        have hf := hQ.form_eq
          ⟨(φn n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩ ⟨(ψ : H), hψQ⟩
        exact hf
    have hadj' := (Submodule.mem_adjoint_iff Q.graph (g, φ' - (c : ℂ) • φ)).mp hadj
      (ψ : H) (Q ⟨(ψ : H), hψQ⟩) ((LinearPMap.mem_graph_iff Q).mpr ⟨⟨(ψ : H), hψQ⟩, rfl, rfl⟩)
    change ⟪Q ⟨(ψ : H), hψQ⟩, g⟫_ℂ - ⟪(ψ : H), φ' - (c : ℂ) • φ⟫_ℂ = 0 at hadj'
    rw [inner_sub_right, inner_smul_right] at hadj'
    rw [hform]
    have hlim_rhs : Tendsto (fun n ↦ (c : ℂ) * ⟪(ψ : H), (φn n : H)⟫_ℂ +
        ⟪Q ⟨(ψ : H), hψQ⟩, Q ⟨(φn n).1,
          (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φn n).2⟩⟫_ℂ) atTop
        (𝓝 ((c : ℂ) * ⟪(ψ : H), φ⟫_ℂ + ⟪Q ⟨(ψ : H), hψQ⟩, g⟫_ℂ)) :=
      (tendsto_const_nhds.mul
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim1)).add
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim2')
    have hsum_eq : (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ + ⟪Q ⟨(ψ : H), hψQ⟩, g⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ := by
      linear_combination sub_eq_zero.mp hadj'
    rwa [hsum_eq] at hlim_rhs

/-- `Theorem thm1`, part (A) (`main.tex:1688-1699`): `S_t = symFormRel t` is symmetric, bounded
below by `m(t)`, has `dom S_t ≤ dom t`, satisfies `\eqref{ppp0}`, and is maximal among symmetric
relations with `dom R ≤ dom t` satisfying `\eqref{ppp0}`. -/
theorem thm1_partA (t : SesquilinearForm H) (ht : t.IsSemibounded) :
    IsSymmRel (symFormRel t) ∧ RelHasLowerBound (symFormRel t) t.lowerBound ∧
      (symFormRel t).relDom ≤ t.domain ∧
      (∀ p ∈ symFormRel t, ∃ hp : p.1 ∈ t.domain,
        ∀ ψ : t.domain, t.form ⟨p.1, hp⟩ ψ = ⟪(ψ : H), p.2⟫_ℂ) ∧
      (∀ R : Submodule ℂ (H × H), IsSymmRel R → R.relDom ≤ t.domain →
        (∀ p ∈ R, ∃ hp : p.1 ∈ t.domain,
          ∀ ψ : t.domain, t.form ⟨p.1, hp⟩ ψ = ⟪(ψ : H), p.2⟫_ℂ) →
        R ≤ symFormRel t) := by
  have hlb_val := SesquilinearForm.hasLowerBound_lowerBound ht
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hlb_val
  have heq := symFormRel_eq_relShiftAdd hQ.isRepresentingMap
  have hlb : RelHasLowerBound (symFormRel t) t.lowerBound := by
    rw [heq, relHasLowerBound_relShiftAdd_iff, sub_self]
    exact relIsNonneg_relComp_adjoint Q
  refine ⟨hlb.isSymmRel, hlb, fun φ hφ ↦ ?_, fun p hp ↦ mem_symFormRel.mp hp, ?_⟩
  · obtain ⟨φ', hmem⟩ := Submodule.mem_relDom.mp hφ
    exact (mem_symFormRel.mp hmem).1
  · intro R _ _ hpair p hp
    exact mem_symFormRel.mpr (hpair p hp)

/-- `Theorem thm1`, part (B) (`main.tex:1701-1715`): `\tilde A_t = extFormRel t ht` is a
self-adjoint extension of `S_t`, bounded below by `m(t)`, satisfying `\eqref{aa1}`, and is
unique among self-adjoint relations satisfying `\eqref{aa1}`. -/
theorem thm1_partB [CompleteSpace H] (t : SesquilinearForm H) (ht : t.IsSemibounded) :
    IsSelfAdjointRel (extFormRel t ht) ∧ symFormRel t ≤ extFormRel t ht ∧
      RelHasLowerBound (extFormRel t ht) t.lowerBound ∧
      (∀ p ∈ extFormRel t ht, ∃ φ : ℕ → t.domain, TendstoInForm t φ p.1 ∧
        ∀ ψ : t.domain, Tendsto (fun n ↦ t.form (φ n) ψ) atTop (𝓝 ⟪(ψ : H), p.2⟫_ℂ)) ∧
      (∀ R : Submodule ℂ (H × H), IsSelfAdjointRel R →
        (∀ p ∈ R, ∃ φ : ℕ → t.domain, TendstoInForm t φ p.1 ∧
          ∀ ψ : t.domain, Tendsto (fun n ↦ t.form (φ n) ψ) atTop (𝓝 ⟪(ψ : H), p.2⟫_ℂ)) →
        R = extFormRel t ht) := by
  have hlb_val := SesquilinearForm.hasLowerBound_lowerBound ht
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hlb_val
  have heq := extFormRel_eq_relShiftAdd ht hQ.isRepresentingMap
  have hsa : IsSelfAdjointRel (extFormRel t ht) := by
    rw [heq, isSelfAdjointRel_relShiftAdd_iff]
    exact isSelfAdjointRel_topologicalClosure_relComp_adjoint Q
  have hlb : RelHasLowerBound (extFormRel t ht) t.lowerBound := by
    rw [heq, relHasLowerBound_relShiftAdd_iff, sub_self]
    exact relIsNonneg_topologicalClosure_relComp_adjoint Q
  refine ⟨hsa, symFormRel_le_extFormRel t ht, hlb, fun p hp ↦ mem_extFormRel.mp hp, ?_⟩
  intro R hR hlim
  exact hR.eq_of_le hsa fun p hp ↦ mem_extFormRel.mpr (hlim p hp)

/-- `Theorem thm1`, part (C) (`main.tex:1716-1725`): for all `c ≤ m(t)` and every
representing map `Q_c` of `t - c`, `S_t = Q_c^* Q_c + c` and `\tilde A_t = Q_c^* Q_c^{**} + c`. -/
theorem thm1_partC (t : SesquilinearForm H) (ht : t.IsSemibounded)
    (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    symFormRel t = relShiftAdd (Q.graph.relComp Q.graph.adjoint) c ∧
      extFormRel t ht = relShiftAdd (Q.graph.topologicalClosure.relComp Q.graph.adjoint) c :=
  ⟨symFormRel_eq_relShiftAdd hQ, extFormRel_eq_relShiftAdd ht hQ⟩

/-- Identities `\label{muldom}` (`main.tex:1861-1865`): `mul S_t = mul \tilde A_t = (dom t)ᗮ`
and `cdom \tilde A_t = cdom t`. -/
theorem relIndet_and_dom_thm1 [CompleteSpace H] (t : SesquilinearForm H)
    (ht : t.IsSemibounded) :
    (symFormRel t).relIndet = t.domainᗮ ∧
      (extFormRel t ht).relIndet = t.domainᗮ ∧
      (extFormRel t ht).relDom.topologicalClosure = t.domain.topologicalClosure := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  have h1 : (symFormRel t).relIndet = t.domainᗮ := by
    rw [symFormRel_eq_relShiftAdd hQ.isRepresentingMap, relIndet_relShiftAdd,
      relIndet_relComp_adjoint, hQ.isRepresentingMap.domain_eq]
  have h2 : (extFormRel t ht).relIndet = t.domainᗮ := by
    rw [extFormRel_eq_relShiftAdd ht hQ.isRepresentingMap, relIndet_relShiftAdd,
      relIndet_topologicalClosure_relComp_adjoint, hQ.isRepresentingMap.domain_eq]
  have h3 : (extFormRel t ht).relDom.topologicalClosure = t.domain.topologicalClosure := by
    rw [Submodule.topologicalClosure_relDom_eq_orthogonal_relIndet_adjoint,
      ← (thm1_partB t ht).1, h2, Submodule.orthogonal_orthogonal_eq_closure]
  exact ⟨h1, h2, h3⟩

/-- Reformulation of `\eqref{aa1}` using the orthogonal operator part `(\tilde A_t)_reg`
(`main.tex:1870-1877`). -/
theorem extFormRel_tendsto_relOpPart [CompleteSpace H] (t : SesquilinearForm H)
    (ht : t.IsSemibounded) {φ φ' : H} (hmem : (φ, φ') ∈ extFormRel t ht) :
    ∃ φn : ℕ → t.domain, TendstoInForm t φn φ ∧
      ∀ ψ : t.domain, Tendsto (fun n ↦ t.form (φn n) ψ) atTop
        (𝓝 ⟪(ψ : H), ((relOpPart (extFormRel t ht) (thm1_partB t ht).1
          ⟨⟨φ, relDom_le_orthogonal_relIndet (thm1_partB t ht).1
            (Submodule.mem_relDom.mpr ⟨φ', hmem⟩)⟩,
            Submodule.mem_relDom.mpr ⟨φ', hmem⟩⟩ : ↥(extFormRel t ht).relIndetᗮ) : H)⟫_ℂ) := by
  obtain ⟨φn, hfn, hwn⟩ := mem_extFormRel.mp hmem
  refine ⟨φn, hfn, fun ψ ↦ ?_⟩
  have hψ_orth : (ψ : H) ∈ (extFormRel t ht).relIndetᗮ := by
    rw [(relIndet_and_dom_thm1 t ht).2.1]
    exact Submodule.le_orthogonal_orthogonal _ ψ.2
  have heq := relOpPart_inner_eq (thm1_partB t ht).1 hmem (ψ := ⟨ψ.1, hψ_orth⟩)
  simpa only [heq] using hwn ψ

/-! ### `Corollary friedr`: First representation theorem for closed forms (`main.tex:1898-1929`) -/

theorem symFormRel_eq_extFormRel_of_isClosedForm {t : SesquilinearForm H}
    (ht : t.IsSemibounded) (hcl : IsClosedForm t) :
    symFormRel t = extFormRel t ht := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  have hQ_cl : Q.IsClosed := (isClosedForm_iff_isClosed hQ.isRepresentingMap).mp hcl
  rw [symFormRel_eq_relShiftAdd hQ.isRepresentingMap,
    extFormRel_eq_relShiftAdd ht hQ.isRepresentingMap, hQ_cl.submodule_topologicalClosure_eq]

/-- `Corollary friedr` (`main.tex:1898-1916`): for a closed semibounded form `t`,
`A_t := symFormRel t = extFormRel t ht` is the unique self-adjoint relation with `dom A_t ≤ dom t`
satisfying `t[φ, ψ] = ⟪(ψ : H), φ'⟫_ℂ`, and for all `c ≤ m(t)` with closed
representing map `Q_c` of `t - c`, `A_t = Q_c^* Q_c + c`. -/
theorem friedrichs_rep_theorem [CompleteSpace H] (t : SesquilinearForm H)
    (ht : t.IsSemibounded) (hcl : IsClosedForm t) :
    IsSelfAdjointRel (symFormRel t) ∧ RelHasLowerBound (symFormRel t) t.lowerBound ∧
      (symFormRel t).relDom ≤ t.domain ∧
      (∀ p ∈ symFormRel t, ∃ hp : p.1 ∈ t.domain,
        ∀ ψ : t.domain, t.form ⟨p.1, hp⟩ ψ = ⟪(ψ : H), p.2⟫_ℂ) ∧
      (∀ R : Submodule ℂ (H × H), IsSelfAdjointRel R → R.relDom ≤ t.domain →
        (∀ p ∈ R, ∃ hp : p.1 ∈ t.domain,
          ∀ ψ : t.domain, t.form ⟨p.1, hp⟩ ψ = ⟪(ψ : H), p.2⟫_ℂ) →
        R = symFormRel t) ∧
      (∀ (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {Q : H →ₗ.[ℂ] K}, IsRepresentingMap t c Q →
        Q.IsClosed ∧ symFormRel t = relShiftAdd (Q.graph.relComp Q.graph.adjoint) c) := by
  have heq := symFormRel_eq_extFormRel_of_isClosedForm ht hcl
  have hA := thm1_partA t ht
  have hB := thm1_partB t ht
  refine ⟨heq ▸ hB.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, ?_, ?_⟩
  · intro R hR hdom hpair
    exact hR.eq_of_le (heq ▸ hB.1) (hA.2.2.2.2 R hR.isSymmRel hdom hpair)
  · intro c K _ _ _ Q hQ
    exact ⟨(isClosedForm_iff_isClosed hQ).mp hcl, symFormRel_eq_relShiftAdd hQ⟩

end RepresentationTheorems

end Papers.arxiv_2401_00584
