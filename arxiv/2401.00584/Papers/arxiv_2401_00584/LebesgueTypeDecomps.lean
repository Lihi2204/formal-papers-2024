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

public import Papers.arxiv_2401_00584.NonnegativeSums
public import Papers.arxiv_2401_00584.LebesgueDecomp
public import PaperLib.Analysis.UnboundedOperator.LebesgueParametrization
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Lebesgue Type Decompositions of Semibounded Forms

Parametrization of all Lebesgue-type sum decompositions `t = t₁ + t₂` of a semibounded
sesquilinear form (`Definition LebTyp`, `Theorem Lebtypep`, `Corollary kwak`, and
`Corollary Lebtypepp`), together with the repaired converse (`t₁.HasLowerBound c`) and a genuine
counterexample on `ℓ²(ℕ, ℂ)` to the literal converse.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.IsLebesgueTypeDecomp`,
  `isLebesgueTypeDecomp_formRegPart_formSingPart`: `Definition LebTyp` and
  canonical Lebesgue decomposition witness.
* `Papers.arxiv_2401_00584.SatisfiesKregQ`, `SatisfiesKsingQ0`, `lebtypep_of_contraction`,
  `exists_contraction_of_isLebesgueTypeDecomp`, `not_lebtypep_converse_literal`:
  `Theorem Lebtypep`, repaired converse
  with `t₁.HasLowerBound c`, and a genuine counterexample on `ℓ²(ℕ, ℂ)` to the literal converse.
* `Papers.arxiv_2401_00584.kwak_formParallelSum`,
  `kwak_isMutuallySingular_iff_isStarProjection`: repaired `Corollary kwak` (under
  `IsMinimalRepresentingMap`; counterexamples without minimality are in
  `Papers.arxiv_2401_00584.KwakCounterexample`).
* `Papers.arxiv_2401_00584.SatisfiesComsum1ap`, `SatisfiesComsum1bp`,
  `lebtypepp_of_isStarProjection`, `lebtypepp_relSingProj_eq_lebesgueDecomp`:
  `Corollary Lebtypepp`.

## Source correspondence

Corresponds to the first half of Section 5 of `arXiv:2401.00584`
(`main.tex:1399-1574`).

## Formalization Notes

1. In `Theorem Lebtypep` (`main.tex:1457-1462`), the literal converse states that every
   Lebesgue-type decomposition `t = t₁ + t₂` yields a nonnegative contraction `K` with
   `t₁ = c + ‖(1 - K)^{1/2} Q ·‖²`, which silently requires `t₁.HasLowerBound c`. This module
   proves both the repaired converse (`exists_contraction_of_isLebesgueTypeDecomp`) and a genuine
   counterexample `not_lebtypep_converse_literal` on `lp (fun _ : ℕ ↦ ℂ) 2`.
2. In `Corollary kwak` (`main.tex:1505-1517`), the statement invokes the conditions of
   `Theorem Lebtypep`, where `Q` is only a representing map rather than a minimal representing
   map (`Proposition repparsum` and `Corollary inter0` require `Q` minimal). See
   `Papers.arxiv_2401_00584.KwakCounterexample` for genuine counterexamples showing both parts of
   literal `Corollary kwak` fail without minimality of `Q`.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section LebesgueTypeDecomps

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Helper bridges between `compPMap`, `lmCompRel`, and form closability/singularity -/

private lemma diag_eq_of_eq {t₁ t₂ : SesquilinearForm H} (heq : t₁ = t₂) {x : H}
    (hx1 : x ∈ t₁.domain) (hx2 : x ∈ t₂.domain) :
    t₁.diag ⟨x, hx1⟩ = t₂.diag ⟨x, hx2⟩ := by
  subst heq
  rfl

private lemma graph_compPMap_eq_lmCompRel {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (R : K₁ →L[ℂ] K₂) (Q : H →ₗ.[ℂ] K₁) :
    (R.toLinearMap.compPMap Q).graph = Q.graph.lmCompRel R.toLinearMap := by
  ext ⟨x, y⟩
  simp only [LinearPMap.mem_graph_iff, Submodule.mem_lmCompRel]
  constructor
  · rintro ⟨hx, rfl, rfl⟩
    exact ⟨Q hx, ⟨hx, rfl, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hx, rfl, rfl⟩, rfl⟩
    exact ⟨hx, rfl, rfl⟩

private lemma isClosableForm_formOfRep_compPMap_iff {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) (R : K →L[ℂ] K) :
    IsClosableForm (formOfRep 0 (R.toLinearMap.compPMap Q)) ↔
      Submodule.IsRelClosable (Q.graph.lmCompRel R.toLinearMap) := by
  rw [isClosableForm_iff_isClosable (isRepresentingMap_formOfRep 0 (R.toLinearMap.compPMap Q)),
    LinearPMap.isClosable_iff_isRelClosable_graph, graph_compPMap_eq_lmCompRel]

private lemma isSingularForm_formOfRep_compPMap_iff {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (R : K →L[ℂ] K) :
    IsSingularForm (formOfRep 0 (R.toLinearMap.compPMap Q)) ↔
      Submodule.IsRelSingular (Q.graph.lmCompRel R.toLinearMap) := by
  rw [isSingularForm_iff_isRelSingular (isNonnegative_formOfRep _)
    (isRepresentingMap_formOfRep 0 _), graph_compPMap_eq_lmCompRel]

private lemma formOfRep_shiftAdd_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (c : ℝ) (Q : H →ₗ.[ℂ] K) :
    (formOfRep 0 Q).shiftAdd c = formOfRep c Q := by
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
    ((SesquilinearForm.isSemibounded_shiftAdd_iff _ c).mpr
      (isNonnegative_formOfRep Q).isSemibounded).isSymmetric
    (isRepresentingMap_formOfRep c Q).isSymmetric
    (SesquilinearForm.shiftAdd_domain (formOfRep 0 Q) c) fun φ ↦ ?_
  have h1 : ∀ hmem, ((formOfRep 0 Q).shiftAdd c).diag ⟨φ.1, hmem⟩ =
      ((‖Q ⟨φ.1, φ.2⟩‖ ^ 2 : ℝ) : ℂ) + ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) := fun hmem ↦ by
    rw [SesquilinearForm.shiftAdd_diag]
    have h := formOfRep_diag 0 Q ⟨φ.1, φ.2⟩
    simp only [zero_mul, zero_add] at h
    change (formOfRep 0 Q).diag ⟨φ.1, φ.2⟩ + ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) = _
    rw [h]
    rfl
  have h2 : (formOfRep c Q).diag φ =
      ((c * ‖(φ : H)‖ ^ 2 + ‖Q ⟨φ.1, φ.2⟩‖ ^ 2 : ℝ) : ℂ) :=
    formOfRep_diag c Q φ
  refine (h1 _).trans ?_
  rw [h2]
  push_cast
  ring

/-! ### `Definition LebTyp` and canonical Lebesgue decomposition (`main.tex:1415-1424`) -/

/-- A Lebesgue-type sum decomposition `t = t₁ + t₂` of a semibounded form `t`
(`Definition LebTyp`, `main.tex:1415-1424`): `dom t = dom t₁ = dom t₂`,
`t = t₁ + t₂`, `t₁` is semibounded and closable, and `t₂` is nonnegative and singular. -/
def IsLebesgueTypeDecomp (t t₁ t₂ : SesquilinearForm H) : Prop :=
  t.domain = t₁.domain ∧ t.domain = t₂.domain ∧ t = t₁ + t₂ ∧
    t₁.IsSemibounded ∧ IsClosableForm t₁ ∧ t₂.IsNonnegative ∧ IsSingularForm t₂

theorem isLebesgueTypeDecomp_def (t t₁ t₂ : SesquilinearForm H) :
    IsLebesgueTypeDecomp t t₁ t₂ ↔
      t.domain = t₁.domain ∧ t.domain = t₂.domain ∧ t = t₁ + t₂ ∧
        t₁.IsSemibounded ∧ IsClosableForm t₁ ∧ t₂.IsNonnegative ∧ IsSingularForm t₂ := Iff.rfl

/-- The canonical Lebesgue decomposition `t = formRegPart t + formSingPart t` is a Lebesgue-type
decomposition (`main.tex:1401-1424`). -/
theorem isLebesgueTypeDecomp_formRegPart_formSingPart [CompleteSpace H] (t : SesquilinearForm H)
    (ht : t.IsSemibounded) :
    IsLebesgueTypeDecomp t (formRegPart t ht) (formSingPart t ht) :=
  ⟨(formRegPart_domain t ht).symm, (formSingPart_domain t ht).symm,
    (formRegPart_add_formSingPart t ht).symm, isSemibounded_formRegPart t ht,
    isClosableForm_formRegPart t ht, isNonnegative_formSingPart t ht,
    isSingularForm_formSingPart t ht⟩

/-! ### `Theorem Lebtypep`: Parametrization by nonnegative contractions (`main.tex:1431-1462`) -/

/-- Condition `\label{KregQ}` (`main.tex:1441-1443`):
`clos {k ∈ cran (1 - K) : (1 - K)^{1/2} k ∈ dom Q^*} = cran (1 - K)`. -/
def SatisfiesKregQ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) (C : K →L[ℂ] K) : Prop :=
  ((LinearMap.range (1 - C).toLinearMap).topologicalClosure ⊓
      Q.graph.adjoint.relDom.comap (1 - C).posSqrt.toLinearMap).topologicalClosure =
    (LinearMap.range (1 - C).toLinearMap).topologicalClosure

theorem satisfiesKregQ_def {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) (C : K →L[ℂ] K) :
    SatisfiesKregQ Q C ↔
      ((LinearMap.range (1 - C).toLinearMap).topologicalClosure ⊓
          Q.graph.adjoint.relDom.comap (1 - C).posSqrt.toLinearMap).topologicalClosure =
        (LinearMap.range (1 - C).toLinearMap).topologicalClosure :=
  Iff.rfl

/-- Condition `\label{KsingQ0}` (`main.tex:1444-1446`): `ran K^{1/2} ∩ dom Q^* ⊆ ker Q^*`. -/
def SatisfiesKsingQ0 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) (C : K →L[ℂ] K) : Prop :=
  LinearMap.range C.posSqrt.toLinearMap ⊓ Q.graph.adjoint.relDom ≤ Q.graph.adjoint.relKer

theorem satisfiesKsingQ0_def {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) (C : K →L[ℂ] K) :
    SatisfiesKsingQ0 Q C ↔
      LinearMap.range C.posSqrt.toLinearMap ⊓ Q.graph.adjoint.relDom ≤ Q.graph.adjoint.relKer :=
  Iff.rfl

private lemma topologicalClosure_range_posSqrt_eq_self {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    (LinearMap.range T.posSqrt.toLinearMap).topologicalClosure =
      (LinearMap.range T.toLinearMap).topologicalClosure := by
  have hsa : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).1
  have h1 : (LinearMap.range T.posSqrt.toLinearMap).topologicalClosure = T.kerᗮ :=
    ContinuousLinearMap.topologicalClosure_range_posSqrt hT
  have h2 : (LinearMap.range T.toLinearMap).topologicalClosure = T.kerᗮ := by
    rw [ContinuousLinearMap.orthogonal_ker, hsa.adjoint_eq]
  exact h1.trans h2.symm

theorem satisfiesKregQ_iff_isRelClosable [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {C : K →L[ℂ] K}
    (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1) :
    SatisfiesKregQ Q C ↔
      Submodule.IsRelClosable (Q.graph.lmCompRel (1 - C).posSqrt.toLinearMap) := by
  have h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  have hsa : IsSelfAdjoint (1 - C).posSqrt := ContinuousLinearMap.isSelfAdjoint_posSqrt (1 - C)
  rw [Submodule.isRelClosable_lmCompRel_iff hsa, SatisfiesKregQ,
    topologicalClosure_range_posSqrt_eq_self h1C]

theorem satisfiesKsingQ0_iff_isRelSingular [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) (C : K →L[ℂ] K) :
    SatisfiesKsingQ0 Q C ↔ Submodule.IsRelSingular (Q.graph.lmCompRel C.posSqrt.toLinearMap) :=
  (Submodule.isRelSingular_lmCompRel_iff (ContinuousLinearMap.isSelfAdjoint_posSqrt C)).symm

/-- `Theorem Lebtypep`, forward direction (`main.tex:1431-1456`): if `Q` represents `t - c` and
`0 ≤ K`, `‖K‖ ≤ 1` satisfies `\eqref{KregQ}` and `\eqref{KsingQ0}`, then
`t₁ = c + ‖(1 - K)^{1/2} Q ·‖²` and `t₂ = ‖K^{1/2} Q ·‖²` give a Lebesgue-type decomposition. -/
theorem lebtypep_of_contraction [CompleteSpace H] {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q)
    {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hreg : SatisfiesKregQ Q C) (hsing : SatisfiesKsingQ0 Q C) :
    let h1C := (1 - C).posSqrt
    let t₁ := formOfRep c (h1C.toLinearMap.compPMap Q)
    let t₂ := formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)
    IsLebesgueTypeDecomp t t₁ t₂ := by
  intro h1C t₁ t₂
  have hQ0 : IsRepresentingMap (t.shiftSub c) 0 Q := isRepresentingMap_shiftSub_zero hQ
  have hlt := lebtype_of_contraction hQ0 hC0 hC1
  have ht1_eq : t₁ = (formOfRep 0 (h1C.toLinearMap.compPMap Q)).shiftAdd c :=
    (formOfRep_shiftAdd_eq c _).symm
  have hdom1 : t.domain = t₁.domain := hQ.domain_eq.symm
  have hdom2 : t.domain = t₂.domain := hQ.domain_eq.symm
  have hsum : t = t₁ + t₂ := by
    have hshift : t.shiftSub c = formOfRep 0 (h1C.toLinearMap.compPMap Q) + t₂ := hlt.2.2.1
    have ht_eq := SesquilinearForm.shiftSub_shiftAdd t c
    have hadd_shift :
        (formOfRep 0 (h1C.toLinearMap.compPMap Q) + t₂).shiftAdd c = t₁ + t₂ := by
      have hdom_eq :
          ((formOfRep 0 (h1C.toLinearMap.compPMap Q) + t₂).shiftAdd c).domain =
            (t₁ + t₂).domain := by
        rw [SesquilinearForm.shiftAdd_domain, SesquilinearForm.add_domain,
          SesquilinearForm.add_domain, formOfRep_domain, formOfRep_domain]
        rfl
      refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
        ((SesquilinearForm.isSemibounded_shiftAdd_iff _ c).mpr
          ((isNonnegative_formOfRep _).add (isNonnegative_formOfRep _)).isSemibounded).isSymmetric
        ((isRepresentingMap_formOfRep c _).isSymmetric.add
          (isNonnegative_formOfRep _).isSymmetric) hdom_eq fun φ ↦ ?_
      have hmemQ : (φ : H) ∈ Q.domain := φ.2.1
      have h1 : ∀ hmem,
          ((formOfRep 0 (h1C.toLinearMap.compPMap Q) + t₂).shiftAdd c).diag ⟨φ.1, hmem⟩ =
            ((‖(h1C.toLinearMap.compPMap Q) ⟨φ.1, hmemQ⟩‖ ^ 2 : ℝ) : ℂ) +
              t₂.diag ⟨φ.1, φ.2.2⟩ + ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) := fun hmem ↦ by
        rw [SesquilinearForm.shiftAdd_diag]
        have h := formOfRep_diag 0 (h1C.toLinearMap.compPMap Q) ⟨φ.1, φ.2.1⟩
        simp only [zero_mul, zero_add] at h
        change (formOfRep 0 (h1C.toLinearMap.compPMap Q)).diag ⟨φ.1, φ.2.1⟩ +
            t₂.diag ⟨φ.1, φ.2.2⟩ + ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) = _
        rw [h]
        rfl
      have h2 : (t₁ + t₂).diag φ =
          ((c * ‖(φ : H)‖ ^ 2 + ‖(h1C.toLinearMap.compPMap Q) ⟨φ.1, hmemQ⟩‖ ^ 2 : ℝ) : ℂ) +
            t₂.diag ⟨φ.1, φ.2.2⟩ := by
        rw [SesquilinearForm.add_diag,
          formOfRep_diag c (h1C.toLinearMap.compPMap Q) ⟨φ.1, φ.2.1⟩]
        rfl
      refine (h1 _).trans ?_
      rw [h2]
      push_cast
      ring
    rw [← ht_eq, hshift, hadd_shift]
  have ht1_sem : t₁.IsSemibounded := (isRepresentingMap_formOfRep c _).isSemibounded
  have ht1_clos : IsClosableForm t₁ := by
    rw [ht1_eq, isClosableForm_shiftAdd_iff, isClosableForm_formOfRep_compPMap_iff]
    exact (satisfiesKregQ_iff_isRelClosable Q hC0 hC1).mp hreg
  have ht2_nn : t₂.IsNonnegative := isNonnegative_formOfRep _
  have ht2_sing : IsSingularForm t₂ := by
    rw [isSingularForm_formOfRep_compPMap_iff]
    exact (satisfiesKsingQ0_iff_isRelSingular Q C).mp hsing
  exact ⟨hdom1, hdom2, hsum, ht1_sem, ht1_clos, ht2_nn, ht2_sing⟩

/-- Repaired `Theorem Lebtypep` converse (`main.tex:1457-1462`): given `t = t₁ + t₂` a
Lebesgue-type decomposition and additionally `ht₁c : t₁.HasLowerBound c`, there exists a
nonnegative contraction `K` satisfying `\eqref{KregQ}`, `\eqref{KsingQ0}`, and
`\eqref{LebB2b}`. -/
theorem exists_contraction_of_isLebesgueTypeDecomp [CompleteSpace H]
    {t t₁ t₂ : SesquilinearForm H} {c : ℝ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q)
    (hdec : IsLebesgueTypeDecomp t t₁ t₂) (ht₁c : t₁.HasLowerBound c) :
    ∃ C : K →L[ℂ] K, 0 ≤ C ∧ ‖C‖ ≤ 1 ∧ SatisfiesKregQ Q C ∧ SatisfiesKsingQ0 Q C ∧
      t₁ = formOfRep c ((1 - C).posSqrt.toLinearMap.compPMap Q) ∧
      t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) := by
  rcases hdec with ⟨hdom1, hdom2, hsum, -, ht1_clos, ht2_nn, ht2_sing⟩
  have hQ0 : IsRepresentingMap (t.shiftSub c) 0 Q := isRepresentingMap_shiftSub_zero hQ
  have hh1_nn : (t₁.shiftSub c).IsNonnegative := SesquilinearForm.IsNonnegative.shiftSub ht₁c
  have hshift : t.shiftSub c = t₁.shiftSub c + t₂ := by
    refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
      hQ0.isSymmetric (hh1_nn.add ht2_nn).isSymmetric ?_ fun φ ↦ ?_
    · rw [SesquilinearForm.shiftSub_domain, SesquilinearForm.add_domain,
        SesquilinearForm.shiftSub_domain, ← hdom1, ← hdom2, inf_idem]
    · have hmem_1 : (φ : H) ∈ t₁.domain := φ.2.1
      have hmem_2 : (φ : H) ∈ t₂.domain := φ.2.2
      have hmem_t : (φ : H) ∈ t.domain := hdom1.symm.le hmem_1
      have ht_add : t.diag ⟨φ.1, hmem_t⟩ = t₁.diag ⟨φ.1, hmem_1⟩ + t₂.diag ⟨φ.1, hmem_2⟩ := by
        subst hsum; rfl
      have hsub_t : ∀ hx, (t.shiftSub c).diag ⟨φ.1, hx⟩ =
          t.diag ⟨φ.1, hmem_t⟩ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) := fun hx ↦ by
        rw [SesquilinearForm.shiftSub_diag]; rfl
      have hsub_1 : ∀ hx, (t₁.shiftSub c).diag ⟨φ.1, hx⟩ =
          t₁.diag ⟨φ.1, hmem_1⟩ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) := fun hx ↦ by
        rw [SesquilinearForm.shiftSub_diag]; rfl
      rw [SesquilinearForm.add_diag, hsub_t _, hsub_1 _, ht_add]
      push_cast
      ring
  have hdom_sh1 : (t.shiftSub c).domain = (t₁.shiftSub c).domain := hdom1
  have hdom_sh2 : (t.shiftSub c).domain = t₂.domain := hdom2
  obtain ⟨C, hC0, hC1, h1eq, h2eq⟩ :=
    exists_contraction_of_add_eq hQ0 hh1_nn ht2_nn hshift hdom_sh1 hdom_sh2
  refine ⟨C, hC0, hC1, ?_, ?_, ?_, h2eq⟩
  · rw [satisfiesKregQ_iff_isRelClosable Q hC0 hC1,
      ← isClosableForm_formOfRep_compPMap_iff, ← h1eq]
    exact (isClosableForm_shiftSub_iff t₁ c).mpr ht1_clos
  · rw [satisfiesKsingQ0_iff_isRelSingular Q C, ← isSingularForm_formOfRep_compPMap_iff, ← h2eq]
    exact ht2_sing
  · have h1add : t₁ = (t₁.shiftSub c).shiftAdd c := (SesquilinearForm.shiftSub_shiftAdd t₁ c).symm
    rw [h1add, h1eq, formOfRep_shiftAdd_eq]

/-- Corollary of `exists_contraction_of_isLebesgueTypeDecomp` when `c = 0` and `t₁` is
nonnegative (`ht₁ : t₁.IsNonnegative`). -/
theorem exists_contraction_of_isLebesgueTypeDecomp_zero [CompleteSpace H]
    {t t₁ t₂ : SesquilinearForm H} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t 0 Q)
    (hdec : IsLebesgueTypeDecomp t t₁ t₂) (ht₁ : t₁.IsNonnegative) :
    ∃ C : K →L[ℂ] K, 0 ≤ C ∧ ‖C‖ ≤ 1 ∧ SatisfiesKregQ Q C ∧ SatisfiesKsingQ0 Q C ∧
      t₁ = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) ∧
      t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) :=
  exists_contraction_of_isLebesgueTypeDecomp hQ hdec
    ((SesquilinearForm.isNonnegative_def t₁).mp ht₁)

/-! #### Genuine-carrier counterexample to literal `Theorem Lebtypep` converse -/

private def finSuppL2Domain' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {φ | ∃ N : ℕ, ∀ n ≥ N, φ n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨N₁, hN₁⟩ := hφ
    obtain ⟨N₂, hN₂⟩ := hψ
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]⟩
  smul_mem' c {φ} hφ := by
    obtain ⟨N, hN⟩ := hφ
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

private lemma mem_lp_finSupp_mul (w : ℕ → ℂ) (φ : finSuppL2Domain') :
    Memℓp (fun n ↦ w n * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n) 2 := by
  obtain ⟨N, hN⟩ := φ.2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [hN n hn]

private def finSuppL2Map (w : ℕ → ℂ) : finSuppL2Domain' →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun φ := ⟨fun n ↦ w n * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n, mem_lp_finSupp_mul w φ⟩
  map_add' φ ψ := by
    ext n
    change w n * ((φ : lp (fun _ : ℕ ↦ ℂ) 2) n + (ψ : lp (fun _ : ℕ ↦ ℂ) 2) n) =
      w n * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n + w n * (ψ : lp (fun _ : ℕ ↦ ℂ) 2) n
    ring
  map_smul' c φ := by
    ext n
    change w n * (c * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n) =
      c * (w n * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n)
    ring

private def expScaledPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := finSuppL2Domain'
  toFun := finSuppL2Map (fun n ↦ if n = 0 then 0 else ((2 ^ n * (n + 1) : ℕ) : ℂ))

private lemma expScaledPMap_apply (u : finSuppL2Domain') (n : ℕ) :
    expScaledPMap u n =
      (if n = 0 then 0 else ((2 ^ n * (n + 1) : ℕ) : ℂ)) * (u : lp (fun _ : ℕ ↦ ℂ) 2) n := rfl

private def rankOneNegZeroForm : SesquilinearForm (lp (fun _ : ℕ ↦ ℂ) 2) where
  domain := ⊤
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ -(φ : lp (fun _ : ℕ ↦ ℂ) 2) 0 * star ((ψ : lp (fun _ : ℕ ↦ ℂ) 2) 0)
          map_add' := fun ψ₁ ψ₂ ↦ by simp; ring
          map_smul' := fun c ψ ↦ by simp; ring }
      map_add' := fun φ₁ φ₂ ↦ by ext ψ; simp; ring
      map_smul' := fun c φ ↦ by ext ψ; simp; ring }

private lemma rankOneNegZeroForm_form (φ ψ : rankOneNegZeroForm.domain) :
    rankOneNegZeroForm.form φ ψ =
      -(φ : lp (fun _ : ℕ ↦ ℂ) 2) 0 * star ((ψ : lp (fun _ : ℕ ↦ ℂ) 2) 0) := rfl

private lemma rankOneNegZeroForm_diag (φ : rankOneNegZeroForm.domain) :
    rankOneNegZeroForm.diag φ =
      -(φ : lp (fun _ : ℕ ↦ ℂ) 2) 0 * star ((φ : lp (fun _ : ℕ ↦ ℂ) 2) 0) := rfl

private lemma isClosable_expScaledPMap : expScaledPMap.IsClosable := by
  rw [LinearPMap.isClosable_iff_isRelClosable_graph, Submodule.isRelClosable_iff_forall_tendsto]
  intro u hu y hlim
  ext n
  have hlim₁ : Tendsto (fun k ↦ (u k).1 n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ lp.norm_apply_le_norm (by norm_num) (u k).1 n) ?_
    exact tendsto_zero_iff_norm_tendsto_zero.mp (continuous_fst.continuousAt.tendsto.comp hlim)
  have hlim₂ : Tendsto (fun k ↦ (u k).2 n) atTop (𝓝 (y n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ lp.norm_apply_le_norm (by norm_num) ((u k).2 - y) n) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.continuousAt.tendsto.comp hlim)
  let c : ℂ := if n = 0 then 0 else ((2 ^ n * (n + 1) : ℕ) : ℂ)
  have hu_eq : ∀ k, (u k).2 n = c * (u k).1 n := fun k ↦ by
    obtain ⟨φ, hφ1, hφ2⟩ := (LinearPMap.mem_graph_iff expScaledPMap).mp (hu k)
    rw [← hφ2, ← hφ1]
    rfl
  have hlim₂' : Tendsto (fun k ↦ (u k).2 n) atTop (𝓝 0) := by
    simpa only [hu_eq, mul_zero] using tendsto_const_nhds.mul hlim₁
  exact tendsto_nhds_unique hlim₂ hlim₂'

private lemma geom_quarter_sum_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hmul : (∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ (k + 1)) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hmul, pow_zero]
    linarith

private lemma geom_quarter_Ico_le (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Ico 1 (N + 1) := by simp
  have hsum := geom_quarter_sum_le (N + 1)
  rw [hsplit, Finset.sum_insert hnot, pow_zero] at hsum
  linarith

private lemma tsum_finSupp_eq_sum (f : ℕ → ℂ) (N : ℕ) (hf : ∀ n ≥ N, f n = 0) :
    (∑' n : ℕ, f n) = ∑ n ∈ Finset.range N, f n :=
  tsum_eq_sum fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    exact hf n hn

private lemma lp_norm_sq_eq_sum_finSupp (x : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ)
    (hx : ∀ n ≥ N, x n = 0) :
    ‖x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
  have hinner : RCLike.re ⟪x, x⟫_ℂ = ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
    rw [lp.inner_eq_tsum, tsum_finSupp_eq_sum _ N (fun n hn ↦ by simp [hx n hn]), map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.mul_conj', RCLike.re_to_complex,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

/-- Genuine-carrier counterexample to the literal un-repaired converse of `Theorem Lebtypep`
(`main.tex:1457-1462`): without `t₁.HasLowerBound c`, a Lebesgue-type decomposition `t = t₁ + t₂`
at `c = 0 ≤ m(t)` need not satisfy `t₁ = c + ‖(1 - K)^{1/2} Q ·‖²`. -/
theorem not_lebtypep_converse_literal :
    ∃ (t t₁ t₂ : SesquilinearForm (lp (fun _ : ℕ ↦ ℂ) 2))
      (c : ℝ) (_ : c ≤ t.lowerBound)
      (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] K),
      t.IsSemibounded ∧ IsRepresentingMap t c Q ∧ IsLebesgueTypeDecomp t t₁ t₂ ∧
        ¬ ∃ C : K →L[ℂ] K, 0 ≤ C ∧ ‖C‖ ≤ 1 ∧ SatisfiesKregQ Q C ∧ SatisfiesKsingQ0 Q C ∧
          t₁ = formOfRep c ((1 - C).posSqrt.toLinearMap.compPMap Q) ∧
          t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) := by
  let H₂ : Type := lp (fun _ : ℕ ↦ ℂ) 2
  let tD : SesquilinearForm H₂ := formOfRep 0 expScaledPMap
  let tB : SesquilinearForm H₂ := rankOneNegZeroForm.restrict finSuppL2Domain'
  have htB_sym : rankOneNegZeroForm.IsSymmetric := by
    rw [SesquilinearForm.isSymmetric_def]
    intro φ ψ
    rw [rankOneNegZeroForm_form, rankOneNegZeroForm_form]
    simp only [star_neg, star_mul, star_star, neg_mul]
  let t₁ : SesquilinearForm H₂ := tD + tB
  have hdom_tD : tD.domain = finSuppL2Domain' := rfl
  have hdom_tB : tB.domain = finSuppL2Domain' := top_inf_eq _
  have hdom_t₁ : t₁.domain = finSuppL2Domain' := by
    change tD.domain ⊓ tB.domain = finSuppL2Domain'
    rw [hdom_tD, hdom_tB, inf_idem]
  have ht₁_clos_D : IsClosableForm tD :=
    (isClosableForm_iff_isClosable (isRepresentingMap_formOfRep 0 expScaledPMap)).mpr
      isClosable_expScaledPMap
  have htB_sym' : tB.IsSymmetric := by
    rw [SesquilinearForm.isSymmetric_def]
    intro φ ψ
    exact (SesquilinearForm.isSymmetric_def _).mp htB_sym ⟨φ.1, trivial⟩ ⟨ψ.1, trivial⟩
  have htB_bd : ∀ φ : tD.domain,
      ‖tB.diag ⟨φ.1, hdom_tB.symm.le φ.2⟩‖ ≤ (1 : ℝ) * ‖(φ : H₂)‖ ^ 2 := fun φ ↦ by
    rw [SesquilinearForm.restrict_diag, rankOneNegZeroForm_diag, neg_mul, norm_neg, norm_mul,
      norm_star, ← sq, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) (φ : H₂) 0) 2
  have ht₁_sem : t₁.IsSemibounded :=
    isSemibounded_add_of_bounded_diag (isNonnegative_formOfRep expScaledPMap).isSemibounded
      htB_sym' hdom_tB.symm.le zero_le_one htB_bd
  have ht₁_clos : IsClosableForm t₁ :=
    (isClosableForm_add_iff_of_bounded_diag htB_sym' hdom_tB.symm.le zero_le_one htB_bd).mpr
      ht₁_clos_D
  let w2PMap : H₂ →ₗ.[ℂ] ℂ :=
    { domain := finSuppL2Domain'
      toFun :=
        { toFun := fun φ ↦ (2 : ℂ) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (φ : H₂) n
          map_add' := fun φ ψ ↦ by
            obtain ⟨N₁, hN₁⟩ := φ.2
            obtain ⟨N₂, hN₂⟩ := ψ.2
            let N := max N₁ N₂
            have h1 := tsum_finSupp_eq_sum (fun n ↦ ((n + 1 : ℕ) : ℂ) * (φ : H₂) n) N
              (fun n hn ↦ by simp [hN₁ n (le_trans (le_max_left _ _) hn)])
            have h2 := tsum_finSupp_eq_sum (fun n ↦ ((n + 1 : ℕ) : ℂ) * (ψ : H₂) n) N
              (fun n hn ↦ by simp [hN₂ n (le_trans (le_max_right _ _) hn)])
            have h12 := tsum_finSupp_eq_sum (fun n ↦ ((n + 1 : ℕ) : ℂ) * (φ + ψ : H₂) n) N
              (fun n hn ↦ by
                change ((n + 1 : ℕ) : ℂ) * ((φ : H₂) n + (ψ : H₂) n) = 0
                rw [hN₁ n (le_trans (le_max_left _ _) hn),
                  hN₂ n (le_trans (le_max_right _ _) hn), add_zero, mul_zero])
            change (2 : ℂ) * (∑' n, ((n + 1 : ℕ) : ℂ) * (φ + ψ : H₂) n) = _
            rw [h12, h1, h2, ← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            change ((n + 1 : ℕ) : ℂ) * ((φ : H₂) n + (ψ : H₂) n) = _
            ring
          map_smul' := fun c φ ↦ by
            obtain ⟨N, hN⟩ := φ.2
            have h1 := tsum_finSupp_eq_sum (fun n ↦ ((n + 1 : ℕ) : ℂ) * (φ : H₂) n) N
              (fun n hn ↦ by simp [hN n hn])
            have hsm := tsum_finSupp_eq_sum (fun n ↦ ((n + 1 : ℕ) : ℂ) * (c • φ : H₂) n) N
              (fun n hn ↦ by
                dsimp only
                rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hN n hn, mul_zero, mul_zero])
            change (2 : ℂ) * (∑' n, ((n + 1 : ℕ) : ℂ) * (c • φ : H₂) n) = _
            rw [hsm, h1, RingHom.id_apply, smul_eq_mul]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            change (2 : ℂ) * (((n + 1 : ℕ) : ℂ) * (c * (φ : H₂) n)) = _
            ring } }
  let t₂ : SesquilinearForm H₂ := formOfRep 0 w2PMap
  have ht₂_nn : t₂.IsNonnegative := isNonnegative_formOfRep w2PMap
  have hdom_t₂ : t₂.domain = finSuppL2Domain' := formOfRep_domain 0 w2PMap
  have ht₂_sing : IsSingularForm t₂ := by
    refine (isSingularForm_iff_tendsto_zero ht₂_nn).mpr fun φ ↦ ?_
    let φw : w2PMap.domain := ⟨φ.1, (SetLike.ext_iff.mp hdom_t₂ _).mp φ.2⟩
    let e : ℕ → finSuppL2Domain' := fun n ↦
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, ⟨n + 1, fun k hk ↦ by
        simp [lp.single_apply, Pi.single_apply]; omega⟩⟩
    have he_val : ∀ n, w2PMap ⟨(e n).1, (e n).2⟩ = (2 : ℂ) * ((n + 1 : ℕ) : ℂ) := fun n ↦ by
      change (2 : ℂ) * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 k) = _
      rw [tsum_eq_single n fun k hk ↦ by simp [lp.single_apply, hk]]
      simp [lp.single_apply]
    let χw : ℕ → w2PMap.domain :=
      fun n ↦ (w2PMap φw / ((2 : ℂ) * ((n + 1 : ℕ) : ℂ))) • ⟨(e n).1, (e n).2⟩
    let χ : ℕ → t₂.domain :=
      fun n ↦ ⟨(χw n).1, (SetLike.ext_iff.mp hdom_t₂ _).mpr (χw n).2⟩
    refine ⟨χ, ?_, ?_⟩
    · have hnorm_e : ∀ n, ‖((e n : finSuppL2Domain') : H₂)‖ = 1 := fun n ↦ by
        change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1
        rw [lp.norm_single (by norm_num), norm_one]
      have hnorm : ∀ n, ‖(χ n : H₂)‖ = (‖w2PMap φw‖ / 2) / (n + 1 : ℝ) := fun n ↦ by
        change ‖(w2PMap φw / ((2 : ℂ) * ((n + 1 : ℕ) : ℂ))) •
          ((e n : finSuppL2Domain') : H₂)‖ = _
        rw [norm_smul, hnorm_e n, mul_one, norm_div, norm_mul, Complex.norm_ofNat,
          Complex.norm_natCast]
        push_cast
        field_simp
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
      exact ⟨Nat.ceil b, fun n hn ↦ by
        have hle : (Nat.ceil b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.le_ceil b]⟩
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hval : w2PMap (χw n - φw) = 0 := by
        rw [w2PMap.map_sub, w2PMap.map_smul, smul_eq_mul, he_val n]
        have hnz : (2 : ℂ) * ((n + 1 : ℕ) : ℂ) ≠ 0 :=
          mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        rw [div_mul_cancel₀ _ hnz, sub_self]
      have hd := formOfRep_diag 0 w2PMap (χw n - φw)
      rw [hval, norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, Complex.ofReal_zero] at hd
      have hd' : t₂.diag (χ n - φ) = (formOfRep 0 w2PMap).diag (χw n - φw) := rfl
      rw [hd', hd]
  let t : SesquilinearForm H₂ := t₁ + t₂
  have ht_dom : t.domain = finSuppL2Domain' := by
    change t₁.domain ⊓ t₂.domain = finSuppL2Domain'
    rw [hdom_t₁, hdom_t₂, inf_idem]
  have ht_nn : t.IsNonnegative := by
    rw [SesquilinearForm.isNonnegative_iff]
    intro φ
    refine ⟨?_, ?_⟩
    · exact (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp
        (ht₁_sem.isSymmetric.add ht₂_nn.isSymmetric) φ
    · obtain ⟨N₀, hN₀⟩ := (show (φ : H₂) ∈ finSuppL2Domain' from ht_dom.le φ.2)
      let N := max N₀ 1
      have hN : ∀ n ≥ N, (φ : H₂) n = 0 := fun n hn ↦ hN₀ n (le_trans (le_max_left _ _) hn)
      have hN1 : 1 ≤ N := le_max_right _ _
      let S_w : ℂ := ∑ n ∈ Finset.Ico 1 (N + 1), ((n + 1 : ℕ) : ℂ) * (φ : H₂) n
      have hsum_w : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (φ : H₂) n) = (φ : H₂) 0 + S_w := by
        rw [tsum_finSupp_eq_sum _ (N + 1)
            (fun n hn ↦ by dsimp only; rw [hN n (by omega), mul_zero]),
          ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
        simp [S_w]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 (N + 1))
        (fun n ↦ (1 / 2 : ℝ) ^ n) (fun n ↦ ((2 ^ n * (n + 1) : ℕ) : ℝ) * ‖(φ : H₂) n‖)
      have hSw_norm : ‖S_w‖ ≤ ∑ n ∈ Finset.Ico 1 (N + 1), ((n + 1 : ℕ) : ℝ) * ‖(φ : H₂) n‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, Complex.norm_natCast]
      have hSw_eq : (∑ n ∈ Finset.Ico 1 (N + 1), ((n + 1 : ℕ) : ℝ) * ‖(φ : H₂) n‖) =
          ∑ n ∈ Finset.Ico 1 (N + 1),
            (1 / 2 : ℝ) ^ n * (((2 ^ n * (n + 1) : ℕ) : ℝ) * ‖(φ : H₂) n‖) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hpow : (1 / 2 : ℝ) ^ n * ((2 ^ n * (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
        rw [← mul_assoc, hpow]
      have hSw_sq : ‖S_w‖ ^ 2 ≤
          (1 / 3 : ℝ) * ∑ n ∈ Finset.Ico 1 (N + 1),
            (((2 ^ n * (n + 1) : ℕ) : ℝ) * ‖(φ : H₂) n‖) ^ 2 := by
        have h1 : ‖S_w‖ ^ 2 ≤ (∑ n ∈ Finset.Ico 1 (N + 1),
            (1 / 2 : ℝ) ^ n * (((2 ^ n * (n + 1) : ℕ) : ℝ) * ‖(φ : H₂) n‖)) ^ 2 := by
          rw [← hSw_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) hSw_norm 2
        have hq : (∑ n ∈ Finset.Ico 1 (N + 1), ((1 / 2 : ℝ) ^ n) ^ 2) =
            ∑ n ∈ Finset.Ico 1 (N + 1), (1 / 4 : ℝ) ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        have hq_le : (∑ n ∈ Finset.Ico 1 (N + 1), ((1 / 2 : ℝ) ^ n) ^ 2) ≤ 1 / 3 := by
          rw [hq]; exact geom_quarter_Ico_le N
        refine h1.trans (hcs.trans ?_)
        exact mul_le_mul_of_nonneg_right hq_le (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
      have hD_norm : ‖expScaledPMap ⟨(φ : H₂), φ.2.1.1⟩‖ ^ 2 =
          ∑ n ∈ Finset.Ico 1 (N + 1), (((2 ^ n * (n + 1) : ℕ) : ℝ) * ‖(φ : H₂) n‖) ^ 2 := by
        rw [lp_norm_sq_eq_sum_finSupp _ (N + 1) (fun n hn ↦ by
            change (if n = 0 then 0 else ((2 ^ n * (n + 1) : ℕ) : ℂ)) * (φ : H₂) n = 0
            rw [hN n (by omega), mul_zero]),
          ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
        have h0 : ‖(expScaledPMap ⟨(φ : H₂), φ.2.1.1⟩) 0‖ ^ 2 = 0 := by
          change ‖(if (0 : ℕ) = 0 then 0 else ((2 ^ 0 * (0 + 1) : ℕ) : ℂ)) * (φ : H₂) 0‖ ^ 2 = 0
          simp
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 : n ≠ 0 := by rw [Finset.mem_Ico] at hn; omega
        change ‖(if n = 0 then 0 else ((2 ^ n * (n + 1) : ℕ) : ℂ)) * (φ : H₂) n‖ ^ 2 = _
        split_ifs with h
        · exact absurd h hn1
        · rw [norm_mul, Complex.norm_natCast]
      have hphi0_sq : ‖(φ : H₂) 0‖ ^ 2 ≤ 2 * ‖(φ : H₂) 0 + S_w‖ ^ 2 + 2 * ‖S_w‖ ^ 2 := by
        have htri : ‖(φ : H₂) 0‖ ≤ ‖(φ : H₂) 0 + S_w‖ + ‖S_w‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le ((φ : H₂) 0 + S_w) S_w
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          sq_nonneg (‖(φ : H₂) 0 + S_w‖ - ‖S_w‖)]
      have hdiag_t : (t.diag φ).re =
          ‖expScaledPMap ⟨(φ : H₂), φ.2.1.1⟩‖ ^ 2 - ‖(φ : H₂) 0‖ ^ 2 +
            4 * ‖(φ : H₂) 0 + S_w‖ ^ 2 := by
        change (tD.diag ⟨(φ : H₂), φ.2.1.1⟩ + tB.diag ⟨(φ : H₂), φ.2.1.2⟩ +
            t₂.diag ⟨(φ : H₂), φ.2.2⟩).re = _
        rw [Complex.add_re, Complex.add_re]
        have hd1 : (tD.diag ⟨(φ : H₂), φ.2.1.1⟩).re =
            ‖expScaledPMap ⟨(φ : H₂), φ.2.1.1⟩‖ ^ 2 := by
          rw [formOfRep_diag, Complex.ofReal_re, zero_mul, zero_add]
          rfl
        have hd2 : (tB.diag ⟨(φ : H₂), φ.2.1.2⟩).re = -‖(φ : H₂) 0‖ ^ 2 := by
          rw [SesquilinearForm.restrict_diag, rankOneNegZeroForm_diag, neg_mul, Complex.neg_re,
            Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hd3 : (t₂.diag ⟨(φ : H₂), φ.2.2⟩).re = 4 * ‖(φ : H₂) 0 + S_w‖ ^ 2 := by
          have hd_raw := formOfRep_diag 0 w2PMap ⟨(φ : H₂), φ.2.2⟩
          simp only [zero_mul, zero_add] at hd_raw
          change ((formOfRep 0 w2PMap).diag ⟨(φ : H₂), φ.2.2⟩).re = _
          rw [hd_raw, Complex.ofReal_re]
          change ‖(2 : ℂ) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (φ : H₂) n‖ ^ 2 = _
          rw [hsum_w, norm_mul, Complex.norm_ofNat, mul_pow]
          norm_num
        rw [hd1, hd2, hd3]
        ring
      rw [hdiag_t]
      rw [← hD_norm] at hSw_sq
      nlinarith [sq_nonneg ‖expScaledPMap ⟨(φ : H₂), φ.2.1.1⟩‖, sq_nonneg ‖(φ : H₂) 0 + S_w‖]
  have ht_lb0 : t.HasLowerBound 0 := (SesquilinearForm.isNonnegative_def t).mp ht_nn
  let e₀ : H₂ := lp.single 2 0 1
  have he₀_dom : e₀ ∈ finSuppL2Domain' := ⟨1, fun k hk ↦ by
    simp [e₀, lp.single_apply, Pi.single_apply]; omega⟩
  have ht_ne : t.domain ≠ ⊥ := by
    intro hbot
    have h0 : e₀ ∈ (⊥ : Submodule ℂ H₂) := by rw [← hbot, ht_dom]; exact he₀_dom
    rw [Submodule.mem_bot] at h0
    have h1 := congrArg (fun v : H₂ ↦ v 0) h0
    simp [e₀, lp.single_apply] at h1
  have hc_le : (0 : ℝ) ≤ t.lowerBound :=
    (SesquilinearForm.hasLowerBound_iff_le_lowerBound ht_nn.isSemibounded ht_ne 0).mp ht_lb0
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t ht_lb0
  refine ⟨t, t₁, t₂, 0, hc_le, K, inferInstance, inferInstance, inferInstance, Q,
    ht_nn.isSemibounded, hQ.isRepresentingMap,
    ⟨ht_dom.trans hdom_t₁.symm, ht_dom.trans hdom_t₂.symm, rfl,
      ht₁_sem, ht₁_clos, ht₂_nn, ht₂_sing⟩, ?_⟩
  rintro ⟨C, _, _, _, _, ht1_eq, -⟩
  have he₀_t1 : e₀ ∈ t₁.domain := hdom_t₁.symm ▸ he₀_dom
  have ht1_nn_at : 0 ≤ (t₁.diag ⟨e₀, he₀_t1⟩).re := by
    have he₀_rep : e₀ ∈ (formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).domain := by
      rw [← ht1_eq]; exact he₀_t1
    have hnn := ((SesquilinearForm.isNonnegative_iff _).mp (isNonnegative_formOfRep
      ((1 - C).posSqrt.toLinearMap.compPMap Q)) ⟨e₀, he₀_rep⟩).2
    have hd := congrArg Complex.re (diag_eq_of_eq ht1_eq he₀_t1 he₀_rep)
    linarith
  have ht1_val : (t₁.diag ⟨e₀, he₀_t1⟩).re = -1 := by
    have hDe0 : expScaledPMap ⟨e₀, he₀_dom⟩ = 0 := by
      ext n
      change (if n = 0 then 0 else ((2 ^ n * (n + 1) : ℕ) : ℂ)) * e₀ n = 0
      by_cases hn : n = 0
      · simp [hn]
      · simp [e₀, lp.single_apply, hn]
    have hdD : (tD.diag ⟨e₀, he₀_dom⟩).re = 0 := by
      let ue₀ : (formOfRep 0 expScaledPMap).domain := ⟨e₀, he₀_dom⟩
      have hd_raw := formOfRep_diag 0 expScaledPMap ue₀
      change ((formOfRep 0 expScaledPMap).diag ue₀).re = 0
      rw [hd_raw, Complex.ofReal_re, show expScaledPMap ue₀ = 0 from hDe0,
        norm_zero, zero_pow two_ne_zero, zero_mul, zero_add]
    have hBe0 : (tB.diag ⟨e₀, hdom_tB.symm.le he₀_dom⟩).re = -1 := by
      rw [SesquilinearForm.restrict_diag, rankOneNegZeroForm_diag, neg_mul]
      simp [e₀, lp.single_apply]
    change (tD.diag ⟨e₀, he₀_dom⟩ + tB.diag ⟨e₀, hdom_tB.symm.le he₀_dom⟩).re = -1
    rw [Complex.add_re, hdD, zero_add, hBe0]
  linarith

/-! ### `Corollary kwak` and `Corollary Lebtypepp` (`main.tex:1505-1564`) -/

/-- `Corollary kwak` (`main.tex:1505-1517`), Case-1 repair requiring `IsMinimalRepresentingMap`:
parallel sum representation `(t₁ - c) : t₂`. -/
theorem kwak_formParallelSum {t t₁ t₂ : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsMinimalRepresentingMap t c Q)
    {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hdec : IsLebesgueTypeDecomp t t₁ t₂)
    (h1eq : t₁ = formOfRep c ((1 - C).posSqrt.toLinearMap.compPMap Q))
    (h2eq : t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q))
    (hh₁ : (t₁.shiftSub c).IsNonnegative :=
      SesquilinearForm.IsNonnegative.shiftSub
        (h1eq ▸
          (isRepresentingMap_formOfRep c
            ((1 - C).posSqrt.toLinearMap.compPMap Q)).hasLowerBound))
    (hh₂ : t₂.IsNonnegative := ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.2.2.2.2.1)
    (hdom : (t₁.shiftSub c).domain = t₂.domain :=
      (SesquilinearForm.shiftSub_domain t₁ c).trans
        (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans
          ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.1))
    (φ ψ : (formParallelSum (t₁.shiftSub c) t₂ hh₁ hh₂ hdom).domain) :
    (formParallelSum (t₁.shiftSub c) t₂ hh₁ hh₂ hdom).form φ ψ =
      ⟪opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1) hC0
        (Q ⟨ψ.1, ((SesquilinearForm.shiftSub_domain t₁ c).trans
          (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans
            hQ.isRepresentingMap.domain_eq.symm)).le
          ((formParallelSum_domain (t₁.shiftSub c) t₂ hh₁ hh₂ hdom).le ψ.2)⟩),
        Q ⟨φ.1, ((SesquilinearForm.shiftSub_domain t₁ c).trans
          (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans
            hQ.isRepresentingMap.domain_eq.symm)).le
          ((formParallelSum_domain (t₁.shiftSub c) t₂ hh₁ hh₂ hdom).le φ.2)⟩⟫_ℂ := by
  have hQ0 : IsMinimalRepresentingMap (t.shiftSub c) 0 Q :=
    (isMinimalRepresentingMap_def _ _ _).mpr
      ⟨isRepresentingMap_shiftSub_zero hQ.isRepresentingMap, hQ.denseRange⟩
  have h1eq' : t₁.shiftSub c = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) := by
    rw [h1eq, formOfRep_shiftSub, sub_self]
  exact formParallelSum_form_eq_opParallelSum hQ0 hC0 hC1 hh₁ hh₂
    ((SesquilinearForm.shiftSub_domain t₁ c).trans
      ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm)
    hdom h1eq' h2eq φ ψ

/-- `Corollary kwak` (`main.tex:1505-1517`), Case-1 repair requiring `IsMinimalRepresentingMap`:
mutual singularity `(t₁ - c) : t₂ = 0` iff `K` is an orthogonal projection. -/
theorem kwak_isMutuallySingular_iff_isStarProjection {t t₁ t₂ : SesquilinearForm H} {c : ℝ}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsMinimalRepresentingMap t c Q)
    {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hdec : IsLebesgueTypeDecomp t t₁ t₂)
    (h1eq : t₁ = formOfRep c ((1 - C).posSqrt.toLinearMap.compPMap Q))
    (h2eq : t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q))
    (hh₁ : (t₁.shiftSub c).IsNonnegative :=
      SesquilinearForm.IsNonnegative.shiftSub
        (h1eq ▸
          (isRepresentingMap_formOfRep c
            ((1 - C).posSqrt.toLinearMap.compPMap Q)).hasLowerBound))
    (hh₂ : t₂.IsNonnegative := ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.2.2.2.2.1)
    (hdom : (t₁.shiftSub c).domain = t₂.domain :=
      (SesquilinearForm.shiftSub_domain t₁ c).trans
        (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans
          ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.1)) :
    IsMutuallySingular (t₁.shiftSub c) t₂ hh₁ hh₂ hdom ↔ IsStarProjection C := by
  have hQ0 : IsMinimalRepresentingMap (t.shiftSub c) 0 Q :=
    (isMinimalRepresentingMap_def _ _ _).mpr
      ⟨isRepresentingMap_shiftSub_zero hQ.isRepresentingMap, hQ.denseRange⟩
  have h1eq' : t₁.shiftSub c = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) := by
    rw [h1eq, formOfRep_shiftSub, sub_self]
  exact isMutuallySingular_iff_isStarProjection hQ0 hC0 hC1 hh₁ hh₂
    ((SesquilinearForm.shiftSub_domain t₁ c).trans
      ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm)
    hdom h1eq' h2eq

/-- Condition `\label{comsum1ap}` (`main.tex:1530-1532`): `clos (ker P ∩ dom Q^*) = ker P`. -/
def SatisfiesComsum1ap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (P : K →L[ℂ] K) : Prop :=
  (LinearMap.ker P.toLinearMap ⊓ Q.graph.adjoint.relDom).topologicalClosure =
    LinearMap.ker P.toLinearMap

theorem satisfiesComsum1ap_def {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (P : K →L[ℂ] K) :
    SatisfiesComsum1ap Q P ↔
      (LinearMap.ker P.toLinearMap ⊓ Q.graph.adjoint.relDom).topologicalClosure =
        LinearMap.ker P.toLinearMap :=
  Iff.rfl

/-- Condition `\label{comsum1bp}` (`main.tex:1533-1535`): `ran P ∩ dom Q^* ⊆ ker Q^*`. -/
def SatisfiesComsum1bp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (P : K →L[ℂ] K) : Prop :=
  LinearMap.range P.toLinearMap ⊓ Q.graph.adjoint.relDom ≤ Q.graph.adjoint.relKer

theorem satisfiesComsum1bp_def {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (P : K →L[ℂ] K) :
    SatisfiesComsum1bp Q P ↔
      LinearMap.range P.toLinearMap ⊓ Q.graph.adjoint.relDom ≤ Q.graph.adjoint.relKer :=
  Iff.rfl

private lemma isStarProjection_norm_le_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
    have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, map_sub]
      have hid : P (P x) = P x := congrArg (· x) hP.isIdempotentElem
      rw [hid, sub_self, inner_zero_right]
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) (P x) (x - P x) horth
    rw [add_sub_cancel, ← sq, ← sq, ← sq] at hnorm
    nlinarith
  nlinarith [sq_nonneg ‖x - P x‖, norm_nonneg (P x), norm_nonneg x]

private lemma isStarProjection_nonneg {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : 0 ≤ P := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint, fun x ↦ ?_⟩
  have hid : P (P x) = P x := congrArg (· x) hP.isIdempotentElem
  have hinner : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    conv_lhs => rw [← hid, ← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
  change 0 ≤ RCLike.re ⟪P x, x⟫_ℂ
  rw [hinner, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  positivity

private lemma ker_isStarProjection_eq_range_one_sub {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    LinearMap.ker P.toLinearMap = LinearMap.range (1 - P).toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    sub_apply, one_apply_eq_self]
  constructor
  · intro hx
    exact ⟨x, by rw [hx, sub_zero]⟩
  · rintro ⟨y, rfl⟩
    have hid : P (P y) = P y := congrArg (· y) hP.isIdempotentElem
    rw [map_sub, hid, sub_self]

private lemma comsum1ap_iff_kregQ {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) :
    SatisfiesComsum1ap Q P ↔ SatisfiesKregQ Q P := by
  have h1P : IsStarProjection (1 - P) := hP.one_sub
  have hsqrt1 : (1 - P).posSqrt = 1 - P := ContinuousLinearMap.posSqrt_of_isStarProjection h1P
  have hker_eq : LinearMap.ker P.toLinearMap = LinearMap.range (1 - P).toLinearMap :=
    ker_isStarProjection_eq_range_one_sub hP
  have hcl : (LinearMap.range (1 - P).toLinearMap).topologicalClosure =
      LinearMap.range (1 - P).toLinearMap := by
    rw [← hker_eq]
    have hclosed : IsClosed (LinearMap.ker P.toLinearMap : Set K) :=
      isClosed_eq P.continuous continuous_const
    exact hclosed.submodule_topologicalClosure_eq
  have hcomap : LinearMap.range (1 - P).toLinearMap ⊓
      Q.graph.adjoint.relDom.comap (1 - P).toLinearMap =
      LinearMap.range (1 - P).toLinearMap ⊓ Q.graph.adjoint.relDom := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      and_congr_right_iff]
    rintro ⟨y, rfl⟩
    have hid : (1 - P) ((1 - P) y) = (1 - P) y := congrArg (· y) h1P.isIdempotentElem
    change (1 - P) ((1 - P) y) ∈ _ ↔ (1 - P) y ∈ _
    rw [hid]
  rw [SatisfiesComsum1ap, SatisfiesKregQ, hsqrt1, hcl, hker_eq, hcomap]

private lemma comsum1bp_iff_ksingQ0 {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) :
    SatisfiesComsum1bp Q P ↔ SatisfiesKsingQ0 Q P := by
  rw [SatisfiesComsum1bp, SatisfiesKsingQ0, ContinuousLinearMap.posSqrt_of_isStarProjection hP]

/-- `Corollary Lebtypepp` (`main.tex:1524-1548`): orthogonal projection parametrization
`\eqref{comsum1ap}`, `\eqref{comsum1bp}`, `\eqref{LebB2bp}`. -/
theorem lebtypepp_of_isStarProjection [CompleteSpace H] {t : SesquilinearForm H} {c : ℝ}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q)
    {P : K →L[ℂ] K} (hP : IsStarProjection P)
    (h1 : SatisfiesComsum1ap Q P) (h2 : SatisfiesComsum1bp Q P) :
    let t₁ := formOfRep c ((1 - P).toLinearMap.compPMap Q)
    let t₂ := formOfRep 0 (P.toLinearMap.compPMap Q)
    IsLebesgueTypeDecomp t t₁ t₂ := by
  have hP0 : 0 ≤ P := isStarProjection_nonneg hP
  have hP1 : ‖P‖ ≤ 1 := isStarProjection_norm_le_one hP
  have hres := lebtypep_of_contraction hQ hP0 hP1
    ((comsum1ap_iff_kregQ Q hP).mp h1) ((comsum1bp_iff_ksingQ0 Q hP).mp h2)
  simpa only [ContinuousLinearMap.posSqrt_of_isStarProjection hP,
    ContinuousLinearMap.posSqrt_of_isStarProjection hP.one_sub] using hres

/-- Special case `P = P₀` (`Q.graph.relSingProj`, orthogonal projection onto `mul Q^{**}`) in
`Corollary Lebtypepp` (`main.tex:1545-1564`) yields the canonical Lebesgue decomposition. -/
theorem lebtypepp_relSingProj_eq_lebesgueDecomp [CompleteSpace H] {t : SesquilinearForm H}
    {c : ℝ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    let P₀ := Q.graph.relSingProj
    let t₁ := formOfRep c ((1 - P₀).toLinearMap.compPMap Q)
    let t₂ := formOfRep 0 (P₀.toLinearMap.compPMap Q)
    SatisfiesComsum1ap Q P₀ ∧ SatisfiesComsum1bp Q P₀ ∧
      IsLebesgueTypeDecomp t t₁ t₂ ∧
      t₁ = formRegPart t hQ.isSemibounded ∧ t₂ = formSingPart t hQ.isSemibounded := by
  intro P₀ t₁ t₂
  have hP0 : IsStarProjection P₀ := Submodule.isStarProjection_relSingProj Q.graph
  have hreg_cl : Submodule.IsRelClosable (Q.graph.lmCompRel (1 - P₀).toLinearMap) := by
    simpa only [Submodule.relRegPart_def] using Submodule.isRelClosable_relRegPart Q.graph
  have hsing_sg : Submodule.IsRelSingular (Q.graph.lmCompRel P₀.toLinearMap) := by
    simpa only [Submodule.relSingPart_def] using Submodule.isRelSingular_relSingPart Q.graph
  have hc1 : SatisfiesComsum1ap Q P₀ := (comsum1ap_iff_kregQ Q hP0).mpr
    ((satisfiesKregQ_iff_isRelClosable Q (isStarProjection_nonneg hP0)
      (isStarProjection_norm_le_one hP0)).mpr (by
        simpa only [ContinuousLinearMap.posSqrt_of_isStarProjection hP0.one_sub] using hreg_cl))
  have hc2 : SatisfiesComsum1bp Q P₀ := (comsum1bp_iff_ksingQ0 Q hP0).mpr
    ((satisfiesKsingQ0_iff_isRelSingular Q P₀).mpr (by
      simpa only [ContinuousLinearMap.posSqrt_of_isStarProjection hP0] using hsing_sg))
  have hdec := lebtypepp_of_isStarProjection hQ hP0 hc1 hc2
  have hreg_eq : t₁ = formRegPart t hQ.isSemibounded := by
    have ht1' : t₁ = formOfRep c (regRepMap Q) := rfl
    rw [ht1']
    exact (formRegPart_eq_formOfRep hQ.isSemibounded hQ).symm
  have hsing_eq : t₂ = formSingPart t hQ.isSemibounded := by
    have ht2' : t₂ = formOfRep 0 (singRepMap Q) := rfl
    rw [ht2']
    exact (formSingPart_eq_formOfRep hQ.isSemibounded hQ).symm
  exact ⟨hc1, hc2, hdec, hreg_eq, hsing_eq⟩

end LebesgueTypeDecomps

end Papers.arxiv_2401_00584
