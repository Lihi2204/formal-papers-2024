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

public import Papers.arxiv_2401_00584.FormConvergence
public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import TauCeti.Analysis.Normed.Operator.Extend

/-!
# Existence, Uniqueness, and Lower Bounds of Representing Maps

Existence and partial-isometry / unitary uniqueness of representing maps (`Lemma exiuni`),
contractive domination factorization, kernel identification, and the lower-bound formula
`\label{brandnew}`.

## Main declarations

* `Papers.arxiv_2401_00584.exists_minimalRepresentingMap`,
  `exists_representingMap`, `exists_minimalRepresentingMap_of_le_lowerBound`,
  `exists_partialIsometry_of_isRepresentingMap`,
  `exists_linearIsometryEquiv_of_isMinimalRepresentingMap`: `Lemma exiuni` and unitary
  uniqueness for minimal representing maps.
* `Papers.arxiv_2401_00584.exists_contraction_of_isContractivelyDominated`: Hilbert-space
  contraction factoring `Q₁` through `Q₂` when `Q₁ ≺_c Q₂`.
* `Papers.arxiv_2401_00584.ker_representingMap`,
  `ker_representingMap_eq_bot_of_lt_lowerBound`,
  `sInf_norm_sq_div_eq_lowerBound_sub`: kernel identity and lower-bound formula `\label{brandnew}`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2401.00584` (`main.tex:476-525`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section RepresentingMaps

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Existence and uniqueness (`Lemma exiuni`) -/

private structure RepQuot (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c) where
  toQuot :
    (t.shiftSub c).domain ⧸ (t.shiftSub c).ker (SesquilinearForm.IsNonnegative.shiftSub hc)

namespace RepQuot

private theorem toQuot_injective {t : SesquilinearForm H} {c : ℝ} {hc : t.HasLowerBound c} :
    Function.Injective (toQuot (t := t) (c := c) (hc := hc)) := by
  rintro ⟨x⟩ ⟨y⟩ rfl
  rfl

private instance instAddCommGroup {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c) :
    AddCommGroup (RepQuot t hc) where
  zero := ⟨0⟩
  add x y := ⟨x.toQuot + y.toQuot⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul z x := ⟨z • x.toQuot⟩
  add_assoc _ _ _ := toQuot_injective (add_assoc _ _ _)
  zero_add _ := toQuot_injective (zero_add _)
  add_zero _ := toQuot_injective (add_zero _)
  neg_add_cancel _ := toQuot_injective (neg_add_cancel _)
  add_comm _ _ := toQuot_injective (add_comm _ _)
  nsmul_zero _ := toQuot_injective (zero_nsmul _)
  nsmul_succ _ _ := toQuot_injective (succ_nsmul _ _)
  zsmul_zero' _ := toQuot_injective (zero_zsmul _)
  zsmul_succ' n a := toQuot_injective <| by
    change ((n.succ : ℤ) • a.toQuot) = (n : ℤ) • a.toQuot + a.toQuot
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := toQuot_injective <| by
    change Int.negSucc n • a.toQuot = -((n.succ : ℤ) • a.toQuot)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg _ _ := toQuot_injective (sub_eq_add_neg _ _)

private instance instModule {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c) :
    Module ℂ (RepQuot t hc) where
  smul a x := ⟨a • x.toQuot⟩
  one_smul _ := toQuot_injective (one_smul ℂ _)
  mul_smul _ _ _ := toQuot_injective (mul_smul _ _ _)
  smul_zero _ := toQuot_injective (smul_zero _)
  smul_add _ _ _ := toQuot_injective (smul_add _ _ _)
  add_smul _ _ _ := toQuot_injective (add_smul _ _ _)
  zero_smul _ := toQuot_injective (zero_smul ℂ _)

private lemma form_quot_wd (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c)
    (ψ₁ φ₁ ψ₂ φ₂ : (t.shiftSub c).domain)
    (hψ : ((t.shiftSub c).ker (SesquilinearForm.IsNonnegative.shiftSub hc)).quotientRel ψ₁ ψ₂)
    (hφ : ((t.shiftSub c).ker (SesquilinearForm.IsNonnegative.shiftSub hc)).quotientRel φ₁ φ₂) :
    (t.shiftSub c).form φ₁ ψ₁ = (t.shiftSub c).form φ₂ ψ₂ := by
  set ht0 := SesquilinearForm.IsNonnegative.shiftSub hc
  have hψ' : ψ₁ - ψ₂ ∈ (t.shiftSub c).ker ht0 := (Submodule.quotientRel_def _).mp hψ
  have hφ' : φ₁ - φ₂ ∈ (t.shiftSub c).ker ht0 := (Submodule.quotientRel_def _).mp hφ
  have hψ0 : ((t.shiftSub c).diag (ψ₁ - ψ₂)).re = 0 := by
    have hm := ((t.shiftSub c).mem_ker_iff ht0 _).mp hψ'
    change ((t.shiftSub c).diag (ψ₁ - ψ₂)).re = 0
    rw [hm, Complex.zero_re]
  have hφ0 : ((t.shiftSub c).diag (φ₁ - φ₂)).re = 0 := by
    have hm := ((t.shiftSub c).mem_ker_iff ht0 _).mp hφ'
    change ((t.shiftSub c).diag (φ₁ - φ₂)).re = 0
    rw [hm, Complex.zero_re]
  have hr := ht0.form_eq_zero_of_diag_re_eq_zero_right φ₁ hψ0
  have hl := ht0.form_eq_zero_of_diag_re_eq_zero_left hφ0 ψ₂
  rw [map_sub] at hr
  rw [map_sub, LinearMap.sub_apply] at hl
  linear_combination hr + hl

private def mkInner (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c)
    (x y : RepQuot t hc) : ℂ :=
  Quotient.lift₂
    (s₁ := ((t.shiftSub c).ker (SesquilinearForm.IsNonnegative.shiftSub hc)).quotientRel)
    (s₂ := ((t.shiftSub c).ker (SesquilinearForm.IsNonnegative.shiftSub hc)).quotientRel)
    (fun ψ φ ↦ (t.shiftSub c).form φ ψ) (form_quot_wd t hc) x.toQuot y.toQuot

private lemma mkInner_mk (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c)
    (ψ φ : (t.shiftSub c).domain) :
    mkInner t hc ⟨Submodule.Quotient.mk ψ⟩ ⟨Submodule.Quotient.mk φ⟩ =
      (t.shiftSub c).form φ ψ :=
  rfl

@[instance_reducible]
private def core (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c) :
    InnerProductSpace.Core ℂ (RepQuot t hc) where
  inner := mkInner t hc
  conj_inner_symm x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Submodule.Quotient.induction_on with | H ψ =>
    induction qy using Submodule.Quotient.induction_on with | H φ =>
    change star (mkInner t hc ⟨Submodule.Quotient.mk φ⟩ ⟨Submodule.Quotient.mk ψ⟩) =
      mkInner t hc ⟨Submodule.Quotient.mk ψ⟩ ⟨Submodule.Quotient.mk φ⟩
    rw [mkInner_mk, mkInner_mk]
    have hsym : (t.shiftSub c).IsSymmetric :=
      (SesquilinearForm.IsNonnegative.shiftSub hc).isSymmetric
    exact ((SesquilinearForm.isSymmetric_def _).mp hsym φ ψ).symm
  re_inner_nonneg x := by
    rcases x with ⟨qx⟩
    induction qx using Submodule.Quotient.induction_on with | H φ =>
    change 0 ≤ (mkInner t hc ⟨Submodule.Quotient.mk φ⟩ ⟨Submodule.Quotient.mk φ⟩).re
    rw [mkInner_mk]
    exact ((SesquilinearForm.isNonnegative_iff _).mp
      (SesquilinearForm.IsNonnegative.shiftSub hc) φ).2
  add_left x y z := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    rcases z with ⟨qz⟩
    induction qx using Submodule.Quotient.induction_on with | H ψ₁ =>
    induction qy using Submodule.Quotient.induction_on with | H ψ₂ =>
    induction qz using Submodule.Quotient.induction_on with | H φ =>
    change mkInner t hc ⟨Submodule.Quotient.mk (ψ₁ + ψ₂)⟩ ⟨Submodule.Quotient.mk φ⟩ =
      mkInner t hc ⟨Submodule.Quotient.mk ψ₁⟩ ⟨Submodule.Quotient.mk φ⟩ +
      mkInner t hc ⟨Submodule.Quotient.mk ψ₂⟩ ⟨Submodule.Quotient.mk φ⟩
    simp only [mkInner_mk, map_add]
  smul_left x y a := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Submodule.Quotient.induction_on with | H ψ =>
    induction qy using Submodule.Quotient.induction_on with | H φ =>
    change mkInner t hc ⟨Submodule.Quotient.mk (a • ψ)⟩ ⟨Submodule.Quotient.mk φ⟩ =
      starRingEnd ℂ a * mkInner t hc ⟨Submodule.Quotient.mk ψ⟩ ⟨Submodule.Quotient.mk φ⟩
    simp only [mkInner_mk, map_smulₛₗ, smul_eq_mul]
  definite x hx := by
    rcases x with ⟨qx⟩
    induction qx using Submodule.Quotient.induction_on with | H φ =>
    change mkInner t hc ⟨Submodule.Quotient.mk φ⟩ ⟨Submodule.Quotient.mk φ⟩ = 0 at hx
    rw [mkInner_mk] at hx
    apply toQuot_injective
    change Submodule.Quotient.mk φ = 0
    rw [Submodule.Quotient.mk_eq_zero, SesquilinearForm.mem_ker_iff]
    exact hx

end RepQuot

/-- Existence of a minimal representing map into a Hilbert space `K : Type u` (`Lemma exiuni`,
`main.tex:476-486`, `main.tex:489-492`). -/
theorem exists_minimalRepresentingMap (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : H →ₗ.[ℂ] K), IsMinimalRepresentingMap t c Q := by
  let instCore : InnerProductSpace.Core ℂ (RepQuot t hc) := RepQuot.core t hc
  let instNorm : NormedAddCommGroup (RepQuot t hc) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (RepQuot t hc) _ _ _ instCore
  let instIPS : InnerProductSpace ℂ (RepQuot t hc) :=
    { instCore.toCore with
      norm_smul_le :=
        (@InnerProductSpace.Core.toNormedSpace ℂ (RepQuot t hc) _ _ _ instCore.toCore).norm_smul_le
      norm_sq_eq_re_inner := fun x ↦ by
        have h1 : ‖x‖ ^ 2 = √(Complex.re (instCore.inner x x)) ^ 2 := rfl
        have hnn : 0 ≤ (instCore.inner x x).re := instCore.re_inner_nonneg x
        rw [h1, Real.sq_sqrt hnn]
        rfl }
  let K := UniformSpace.Completion (RepQuot t hc)
  let ht0 := SesquilinearForm.IsNonnegative.shiftSub hc
  let N := (t.shiftSub c).ker ht0
  let mkFun : t.domain →ₗ[ℂ] K :=
    { toFun := fun φ ↦
        ((⟨Submodule.Quotient.mk (p := N) ⟨φ.1, φ.2⟩⟩ : RepQuot t hc) : K)
      map_add' := fun φ ψ ↦ by
        have hadd : (⟨(φ + ψ).1, (φ + ψ).2⟩ : (t.shiftSub c).domain) =
            ⟨φ.1, φ.2⟩ + ⟨ψ.1, ψ.2⟩ := rfl
        change ((⟨Submodule.Quotient.mk (p := N) ⟨(φ + ψ).1, (φ + ψ).2⟩⟩ : RepQuot t hc) : K) = _
        rw [hadd, Submodule.Quotient.mk_add]
        have h : (⟨Submodule.Quotient.mk (p := N) ⟨φ.1, φ.2⟩ +
            Submodule.Quotient.mk (p := N) ⟨ψ.1, ψ.2⟩⟩ : RepQuot t hc) =
            ⟨Submodule.Quotient.mk ⟨φ.1, φ.2⟩⟩ + ⟨Submodule.Quotient.mk ⟨ψ.1, ψ.2⟩⟩ := rfl
        rw [h, UniformSpace.Completion.coe_add]
      map_smul' := fun a φ ↦ by
        have hsm : (⟨(a • φ).1, (a • φ).2⟩ : (t.shiftSub c).domain) = a • ⟨φ.1, φ.2⟩ := rfl
        change ((⟨Submodule.Quotient.mk (p := N) ⟨(a • φ).1, (a • φ).2⟩⟩ : RepQuot t hc) : K) = _
        rw [hsm, Submodule.Quotient.mk_smul]
        have h : (⟨a • Submodule.Quotient.mk (p := N) ⟨φ.1, φ.2⟩⟩ : RepQuot t hc) =
            a • ⟨Submodule.Quotient.mk ⟨φ.1, φ.2⟩⟩ := rfl
        rw [h, UniformSpace.Completion.coe_smul, RingHom.id_apply] }
  let Q : H →ₗ.[ℂ] K := ⟨t.domain, mkFun⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, Q, ?_⟩
  rw [isMinimalRepresentingMap_def, isRepresentingMap_def]
  refine ⟨⟨rfl, fun φ ψ ↦ ?_⟩, ?_⟩
  · change (t.shiftSub c).form φ ψ =
      ⟪((⟨Submodule.Quotient.mk (p := N) ⟨ψ.1, ψ.2⟩⟩ : RepQuot t hc) : K),
        ((⟨Submodule.Quotient.mk (p := N) ⟨φ.1, φ.2⟩⟩ : RepQuot t hc) : K)⟫_ℂ
    rw [UniformSpace.Completion.inner_coe]
    exact (RepQuot.mkInner_mk t hc ⟨ψ.1, ψ.2⟩ ⟨φ.1, φ.2⟩).symm
  · rw [Metric.dense_iff]
    intro k ε hε
    have hsurj : Function.Surjective (fun φ : t.domain ↦
        (⟨Submodule.Quotient.mk (p := N) ⟨φ.1, φ.2⟩⟩ : RepQuot t hc)) := by
      rintro ⟨q⟩
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective N q
      exact ⟨⟨φ.1, φ.2⟩, rfl⟩
    have hopen : @IsOpen K (UniformSpace.Completion.uniformSpace (RepQuot t hc)).toTopologicalSpace
        { y : K | dist k y < ε } :=
      @Continuous.isOpen_preimage K ℝ
        (UniformSpace.Completion.uniformSpace (RepQuot t hc)).toTopologicalSpace _
        (fun y : K ↦ dist k y)
        (@UniformSpace.Completion.continuous_dist (RepQuot t hc) K _
          (UniformSpace.Completion.uniformSpace (RepQuot t hc)).toTopologicalSpace
          (fun _ ↦ k) id continuous_const continuous_id)
        (Set.Iio ε) isOpen_Iio
    have hne : ({ y : K | dist k y < ε } : Set K).Nonempty :=
      ⟨k, by simp [hε]⟩
    obtain ⟨x, hx⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open hopen hne
    obtain ⟨φ, hφ⟩ := hsurj x
    refine ⟨Q φ, ?_, ⟨φ, rfl⟩⟩
    rw [Metric.mem_ball, UniformSpace.Completion.dist_comm]
    have hQx : Q φ = (x : K) := by
      change ((⟨Submodule.Quotient.mk (p := N) ⟨φ.1, φ.2⟩⟩ : RepQuot t hc) : K) = (x : K)
      congr 1
    rw [hQx]
    exact hx

/-- Existence of a representing map for `t - c` (`Lemma exiuni`, `main.tex:476-479`). -/
theorem exists_representingMap (t : SesquilinearForm H) {c : ℝ} (hc : t.HasLowerBound c) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : H →ₗ.[ℂ] K), IsRepresentingMap t c Q := by
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  exact ⟨K, inferInstance, inferInstance, inferInstance, Q, hQ.isRepresentingMap⟩

/-- Existence of a minimal representing map from `c ≤ m(t)` on a nontrivial domain
(`Lemma exiuni`, `main.tex:476-486`). -/
theorem exists_minimalRepresentingMap_of_le_lowerBound {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) (hne : t.domain ≠ ⊥) {c : ℝ} (hc : c ≤ t.lowerBound) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : H →ₗ.[ℂ] K), IsMinimalRepresentingMap t c Q :=
  exists_minimalRepresentingMap t
    ((SesquilinearForm.hasLowerBound_iff_le_lowerBound hsem hne c).mpr hc)

/-- When `Q₁ ≺_c Q₂` into Hilbert spaces `K₁, K₂`, there is a contraction `V : K₂ →L[ℂ] K₁`
satisfying `V (Q₂ φ) = Q₁ φ` on `Q₂.domain` and vanishing on `(ran Q₂)ᗮ`. -/
theorem exists_contraction_of_isContractivelyDominated {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂} (h : IsContractivelyDominated Q₁ Q₂) :
    ∃ V : K₂ →L[ℂ] K₁, ‖V‖ ≤ 1 ∧
      (∀ φ : Q₂.domain, V (Q₂ φ) = Q₁ ⟨φ.1, ((isContractivelyDominated_def _ _).mp h).1 φ.2⟩) ∧
      (LinearMap.range Q₂.toFun)ᗮ ≤ LinearMap.ker V.toLinearMap := by
  obtain ⟨hdom, hnorm⟩ := (isContractivelyDominated_def Q₁ Q₂).mp h
  have huniq : ∀ {φ ψ : Q₂.domain}, Q₂ φ = Q₂ ψ → Q₁ ⟨φ.1, hdom φ.2⟩ = Q₁ ⟨ψ.1, hdom ψ.2⟩ := by
    intro φ ψ heq
    have h0 : ‖Q₁ ⟨(φ - ψ).1, hdom (φ - ψ).2⟩‖ ≤ ‖Q₂ (φ - ψ)‖ := hnorm (φ - ψ)
    rw [Q₂.map_sub, heq, sub_self, norm_zero] at h0
    have hsub : (⟨(φ - ψ).1, hdom (φ - ψ).2⟩ : Q₁.domain) =
        ⟨φ.1, hdom φ.2⟩ - ⟨ψ.1, hdom ψ.2⟩ := rfl
    rw [hsub, Q₁.map_sub] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  let R := LinearMap.range Q₂.toFun
  have hex : ∀ y : R, ∃ φ : Q₂.domain, Q₂ φ = (y : K₂) := fun y ↦ y.2
  choose s hs using hex
  have hs_eq : ∀ {φ : Q₂.domain} (y : R), Q₂ φ = (y : K₂) →
      Q₁ ⟨φ.1, hdom φ.2⟩ = Q₁ ⟨(s y).1, hdom (s y).2⟩ := fun y hφ ↦ huniq (hφ.trans (hs y).symm)
  let fL : R →ₗ[ℂ] K₁ :=
    { toFun := fun y ↦ Q₁ ⟨(s y).1, hdom (s y).2⟩
      map_add' := fun y z ↦ by
        have hsub : (⟨(s (y + z)).1, hdom (s (y + z)).2⟩ : Q₁.domain) =
            ⟨(s (y + z)).1, hdom (s (y + z)).2⟩ := rfl
        have had := Q₁.map_add ⟨(s y).1, hdom (s y).2⟩ ⟨(s z).1, hdom (s z).2⟩
        have hsum : Q₂ (s y + s z) = ((y + z : R) : K₂) := by
          rw [Q₂.map_add, hs y, hs z]; rfl
        have heq := hs_eq (y + z) hsum
        have hadd_sub : (⟨(s y + s z).1, hdom (s y + s z).2⟩ : Q₁.domain) =
            ⟨(s y).1, hdom (s y).2⟩ + ⟨(s z).1, hdom (s z).2⟩ := rfl
        rw [hadd_sub, had] at heq
        exact heq.symm
      map_smul' := fun a y ↦ by
        have hsm := Q₁.map_smul a ⟨(s y).1, hdom (s y).2⟩
        have hprod : Q₂ (a • s y) = ((a • y : R) : K₂) := by
          rw [Q₂.map_smul, hs y]; rfl
        have heq := hs_eq (a • y) hprod
        have hsm_sub : (⟨(a • s y).1, hdom (a • s y).2⟩ : Q₁.domain) =
            a • ⟨(s y).1, hdom (s y).2⟩ := rfl
        rw [hsm_sub, hsm] at heq
        exact heq.symm }
  have hfL_bd : ∀ y : R, ‖fL y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    rw [one_mul]
    calc ‖Q₁ ⟨(s y).1, hdom (s y).2⟩‖ ≤ ‖Q₂ (s y)‖ := hnorm (s y)
      _ = ‖(y : K₂)‖ := by rw [hs y]
  let M : Submodule ℂ K₂ := R.topologicalClosure
  have : CompleteSpace M := R.isClosed_topologicalClosure.completeSpace_coe
  let ι : R →ₗ[ℂ] M :=
    LinearMap.codRestrict M R.subtype fun y ↦ Submodule.le_topologicalClosure _ y.2
  have hι_dense : DenseRange ι := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    rintro ⟨z, hz⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hz : z ∈ closure (R : Set K₂))
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr hlim)
      (Filter.Eventually.of_forall fun n ↦ ⟨⟨u n, hu n⟩, rfl⟩)
  let V₀ : M →L[ℂ] K₁ := fL.extendOfNorm ι
  let V : K₂ →L[ℂ] K₁ := V₀.comp M.orthogonalProjectionOnto
  have hP_norm : ‖M.orthogonalProjectionOnto‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      exact M.norm_starProjection_apply_le x
  refine ⟨V, (ContinuousLinearMap.opNorm_comp_le V₀ M.orthogonalProjectionOnto).trans
    ((mul_le_mul (LinearMap.opNorm_extendOfNorm_le hι_dense zero_le_one hfL_bd) hP_norm
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)), fun φ ↦ ?_, fun y hy ↦ ?_⟩
  · let yR : R := ⟨Q₂ φ, ⟨φ, rfl⟩⟩
    have hV : V (Q₂ φ) = fL yR := by
      change V₀ (M.orthogonalProjectionOnto (ι yR : K₂)) = fL yR
      rw [M.orthogonalProjectionOnto_mem_subspace_eq_self (ι yR),
        LinearMap.extendOfNorm_eq hι_dense ⟨1, hfL_bd⟩]
    rw [hV]
    exact (hs_eq yR rfl).symm
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hyM : y ∈ Mᗮ := by
      rwa [Submodule.orthogonal_closure R]
    have hproj : M.orthogonalProjectionOnto y = 0 :=
      M.orthogonalProjectionOnto_eq_zero_iff.mpr hyM
    change V₀ (M.orthogonalProjectionOnto y) = 0
    rw [hproj, map_zero]

/-- Uniqueness in `Lemma exiuni` (`main.tex:480-486`): any two representing maps `Q, Q'` for
`t - c` are intertwined by a partial isometry `V : K →L[ℂ] K'` with initial space `closure (ran Q)`
and final space `closure (ran Q')`. -/
theorem exists_partialIsometry_of_isRepresentingMap {t : SesquilinearForm H} {c : ℝ}
    {K K' : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {Q : H →ₗ.[ℂ] K} {Q' : H →ₗ.[ℂ] K'}
    (hQ : IsRepresentingMap t c Q) (hQ' : IsRepresentingMap t c Q') :
    ∃ V : K →L[ℂ] K', V.IsPartialIsometry ∧
      (LinearMap.ker V.toLinearMap)ᗮ = (LinearMap.range Q.toFun).topologicalClosure ∧
      LinearMap.range V.toLinearMap = (LinearMap.range Q'.toFun).topologicalClosure ∧
      ∀ (φ : Q.domain) (φ' : Q'.domain), (φ : H) = (φ' : H) → V (Q φ) = Q' φ' := by
  have hdom_eq : Q.domain = Q'.domain := hQ.domain_eq.trans hQ'.domain_eq.symm
  have hnorm_eq : ∀ φ : Q.domain, ‖Q' ⟨φ.1, (SetLike.ext_iff.mp hdom_eq _).mp φ.2⟩‖ = ‖Q φ‖ := by
    intro φ
    let φ' : Q'.domain := ⟨φ.1, (SetLike.ext_iff.mp hdom_eq _).mp φ.2⟩
    let ψt : (t.shiftSub c).domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩
    have h1 := congrArg Complex.re (hQ.shiftSub_diag_eq φ)
    have h2 := congrArg Complex.re (hQ'.shiftSub_diag_eq φ')
    simp only [Complex.ofReal_re] at h1 h2
    have h1' : ((t.shiftSub c).diag ψt).re = ‖Q φ‖ ^ 2 := by convert h1
    have h2' : ((t.shiftSub c).diag ψt).re = ‖Q' φ'‖ ^ 2 := by convert h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2'.symm.trans h1')
  have hcd : IsContractivelyDominated Q' Q :=
    (isContractivelyDominated_def Q' Q).mpr ⟨hdom_eq.le, fun φ ↦ (hnorm_eq φ).le⟩
  obtain ⟨V, _, hVQ, hVker⟩ := exists_contraction_of_isContractivelyDominated hcd
  set M := (LinearMap.range Q.toFun).topologicalClosure
  set M' := (LinearMap.range Q'.toFun).topologicalClosure
  have hM_norm : ∀ y ∈ M, ‖V y‖ = ‖y‖ := by
    intro y hy
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hy : y ∈ closure (_ : Set K))
    choose φ hφ using fun n ↦ hu n
    have hnorm_u : ∀ n, ‖V (u n)‖ = ‖u n‖ := fun n ↦ by
      have hu' : Q (φ n) = u n := hφ n
      rw [← hu', hVQ (φ n)]
      exact hnorm_eq (φ n)
    have hVlim : Tendsto (fun n ↦ ‖V (u n)‖) atTop (𝓝 ‖V y‖) :=
      (V.continuous.norm.continuousAt.tendsto).comp hlim
    have hulim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖y‖) :=
      (continuous_norm.continuousAt.tendsto).comp hlim
    exact tendsto_nhds_unique (hVlim.congr fun n ↦ hnorm_u n) hulim
  have hker_eq : LinearMap.ker V.toLinearMap = Mᗮ := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
      have hxM : V (M.starProjection x) = 0 := by
        have hmem_orth : x - M.starProjection x ∈ Mᗮ := M.sub_starProjection_mem_orthogonal x
        have hker2 : Mᗮ ≤ LinearMap.ker V.toLinearMap := by
          change (LinearMap.range Q.toFun).topologicalClosureᗮ ≤ _
          rwa [Submodule.orthogonal_closure]
        have hVsub : V (x - M.starProjection x) = 0 := hker2 hmem_orth
        rw [map_sub, hx, zero_sub, neg_eq_zero] at hVsub
        exact hVsub
      have hn0 : ‖M.starProjection x‖ = 0 := by
        rw [← hM_norm _ (M.starProjection_apply_mem x), hxM, norm_zero]
      have hp0 : M.starProjection x = 0 := norm_eq_zero.mp hn0
      have hmem_ker : x ∈ M.starProjection.ker := hp0
      rwa [M.ker_starProjection] at hmem_ker
    · change (LinearMap.range Q.toFun).topologicalClosureᗮ ≤ _
      rwa [Submodule.orthogonal_closure]
  have hker_orth : (LinearMap.ker V.toLinearMap)ᗮ = M := by
    rw [hker_eq, M.orthogonal_orthogonal]
  have hPI : V.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff_norm_map]
    intro x hx
    rw [show V.kerᗮ = M from hker_orth] at hx
    exact hM_norm x hx
  have hrange : LinearMap.range V.toLinearMap = M' := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx_proj : V x = V (M.starProjection x) := by
        have hdiff : x - M.starProjection x ∈ LinearMap.ker V.toLinearMap := by
          rw [hker_eq]
          exact M.sub_starProjection_mem_orthogonal x
        exact sub_eq_zero.mp ((LinearMap.mem_ker.mp hdiff).symm ▸ (map_sub V x _).symm)
      change V x ∈ M'
      rw [hx_proj]
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
        ((M.starProjection_apply_mem x : M.starProjection x ∈ closure (_ : Set K)))
      choose φ hφ using fun n ↦ hu n
      have hVu : ∀ n, V (u n) ∈ (LinearMap.range Q'.toFun : Set K') := fun n ↦ by
        have hu' : Q (φ n) = u n := hφ n
        rw [← hu', hVQ (φ n)]
        exact ⟨⟨(φ n).1, (SetLike.ext_iff.mp hdom_eq _).mp (φ n).2⟩, rfl⟩
      exact (LinearMap.range Q'.toFun).isClosed_topologicalClosure.mem_of_tendsto
        (V.continuous.tendsto _ |>.comp hlim)
        (Filter.Eventually.of_forall fun n ↦
          Submodule.le_topologicalClosure (LinearMap.range Q'.toFun) (hVu n))
    · have hsub : LinearMap.range Q'.toFun ≤ LinearMap.range V.toLinearMap := by
        rintro _ ⟨φ', rfl⟩
        refine ⟨Q ⟨φ'.1, (SetLike.ext_iff.mp hdom_eq _).mpr φ'.2⟩, ?_⟩
        change V (Q ⟨φ'.1, (SetLike.ext_iff.mp hdom_eq _).mpr φ'.2⟩) = Q' φ'
        rw [hVQ ⟨φ'.1, (SetLike.ext_iff.mp hdom_eq _).mpr φ'.2⟩]
      exact Submodule.topologicalClosure_minimal _ hsub hPI.isClosed_range
  refine ⟨V, hPI, hker_orth, hrange, fun φ φ' hφ ↦ ?_⟩
  rw [hVQ φ]
  congr 1
  exact Subtype.ext hφ

/-- Unitary uniqueness for minimal representing maps (`main.tex:494-500`). -/
theorem exists_linearIsometryEquiv_of_isMinimalRepresentingMap {t : SesquilinearForm H} {c : ℝ}
    {K K' : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {Q : H →ₗ.[ℂ] K} {Q' : H →ₗ.[ℂ] K'}
    (hQ : IsMinimalRepresentingMap t c Q) (hQ' : IsMinimalRepresentingMap t c Q') :
    ∃ U : K ≃ₗᵢ[ℂ] K',
      ∀ (φ : Q.domain) (φ' : Q'.domain), (φ : H) = (φ' : H) → U (Q φ) = Q' φ' := by
  obtain ⟨V, hPI, hker_orth, hrange, hVeq⟩ :=
    exists_partialIsometry_of_isRepresentingMap hQ.isRepresentingMap hQ'.isRepresentingMap
  have hM : (LinearMap.range Q.toFun).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hQ.denseRange
  have hM' : (LinearMap.range Q'.toFun).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hQ'.denseRange
  have hnorm : ∀ x : K, ‖V x‖ = ‖x‖ := fun x ↦
    hPI.norm_map (by rw [hker_orth, hM]; trivial)
  have hsurj : Function.Surjective V := by
    change Function.Surjective V.toLinearMap
    rw [← LinearMap.range_eq_top, hrange, hM']
  let iso : K →ₗᵢ[ℂ] K' := ⟨V.toLinearMap, hnorm⟩
  exact ⟨LinearIsometryEquiv.ofSurjective iso hsurj, hVeq⟩

/-! ### Kernel and lower bound -/

/-- Kernel identification `ker Q_c = ker (t - c)` (`main.tex:506-508`). -/
theorem ker_representingMap {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (φ : Q.domain) :
    Q φ = 0 ↔
      (⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩ : (t.shiftSub c).domain) ∈
        (t.shiftSub c).ker (SesquilinearForm.IsNonnegative.shiftSub hQ.hasLowerBound) := by
  rw [SesquilinearForm.mem_ker_iff]
  have hd := hQ.shiftSub_diag_eq φ
  have hd' : (t.shiftSub c).diag ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩ =
      ((‖Q φ‖ ^ 2 : ℝ) : ℂ) := by convert hd
  rw [hd']
  simp [Complex.ofReal_eq_zero]

/-- If `c < m(t)` then `Q_c` has trivial kernel (`main.tex:509`). -/
theorem ker_representingMap_eq_bot_of_lt_lowerBound {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (hlt : c < t.lowerBound) :
    Q.ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro φ hφ
  by_cases h0 : (φ : H) = 0
  · exact Subtype.ext h0
  · exfalso
    have hlb := (SesquilinearForm.hasLowerBound_def t t.lowerBound).mp
      (SesquilinearForm.hasLowerBound_lowerBound hQ.isSemibounded)
    let ψt : t.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩
    have hφ' : t.lowerBound * ‖(φ : H)‖ ^ 2 ≤ (t.diag ψt).re := (hlb ψt).2
    have hdiag := congrArg Complex.re (hQ.diag_eq φ)
    rw [Complex.ofReal_re, hφ, norm_zero, zero_pow two_ne_zero, add_zero] at hdiag
    have hpos : 0 < ‖(φ : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hlt' : c * ‖(φ : H)‖ ^ 2 < t.lowerBound * ‖(φ : H)‖ ^ 2 :=
      mul_lt_mul_of_pos_right hlt hpos
    have hdiag' : (t.diag ψt).re = c * ‖(φ : H)‖ ^ 2 := by convert hdiag
    linarith

/-- Lower bound formula `\label{brandnew}` (`main.tex:516-519`):
`inf { ‖Q_c φ‖² / ‖φ‖² | φ ∈ dom t, φ ≠ 0 } = m(t) - c`. -/
theorem sInf_norm_sq_div_eq_lowerBound_sub {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (hne : t.domain ≠ ⊥) :
    sInf { r : ℝ | ∃ φ : Q.domain, (φ : H) ≠ 0 ∧ r = ‖Q φ‖ ^ 2 / ‖(φ : H)‖ ^ 2 } =
      t.lowerBound - c := by
  have heq : { r : ℝ | ∃ φ : Q.domain, (φ : H) ≠ 0 ∧ r = ‖Q φ‖ ^ 2 / ‖(φ : H)‖ ^ 2 } =
      { r : ℝ | ∃ φ : (t.shiftSub c).domain,
        (φ : H) ≠ 0 ∧ r = ((t.shiftSub c).diag φ).re / ‖(φ : H)‖ ^ 2 } := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      let ψt : (t.shiftSub c).domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩
      refine ⟨ψt, hφ, ?_⟩
      have hd := congrArg Complex.re (hQ.shiftSub_diag_eq φ)
      simp only [Complex.ofReal_re] at hd
      have hd' : ((t.shiftSub c).diag ψt).re = ‖Q φ‖ ^ 2 := by convert hd
      rw [hd']
    · rintro ⟨φ, hφ, rfl⟩
      have hmem : (φ : H) ∈ Q.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mpr φ.2
      refine ⟨⟨φ.1, hmem⟩, hφ, ?_⟩
      have hd := congrArg Complex.re (hQ.shiftSub_diag_eq ⟨φ.1, hmem⟩)
      simp only [Complex.ofReal_re] at hd
      have hd' : ((t.shiftSub c).diag φ).re = ‖Q ⟨φ.1, hmem⟩‖ ^ 2 := by convert hd
      rw [hd']
  rw [heq, ← SesquilinearForm.lowerBound_def (t.shiftSub c),
    SesquilinearForm.lowerBound_shiftSub hQ.isSemibounded hne c]

end RepresentingMaps

end Papers.arxiv_2401_00584
