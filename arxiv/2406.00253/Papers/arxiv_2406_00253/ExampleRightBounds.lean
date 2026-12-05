module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.Example

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Right Global and Finitistic Dimensions of Example 2.5

This module completes Example 2.5 (`ex:findim and op arbitrarily different`) of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`, `Submission_v3.tex`) by proving
`gldim Λ = ⊤` and the upper bound `Findim Λ ≤ n` via radical-square-zero syzygy support descent
for `1 ≤ n`, establishing `findim Λ = Findim Λ = n`.

## Main results

* `exampleAlg_gldimRight_eq_top`: `gldim Λ = ⊤` (for `1 ≤ n`).
* `exampleAlg_FindimRight_eq`: `Findim Λ = n` (for `1 ≤ n`).
* `exampleAlg_findimRight_eq`: `findim Λ = n` (for `1 ≤ n`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti TauCeti.PathAlgebra

universe u

section RightUpperBounds

variable (K : Type u) [Field K] (n : ℕ)

private lemma ideal_pow_two_op {R : Type*} [Ring R] (J : Ideal R) : J ^ 2 = J * J := by
  rw [Submodule.pow_succ, Submodule.pow_one]

private lemma unop_mem_jacobson_of_mem_op {r : (ExampleAlg K n)ᵐᵒᵖ}
    (hr : r ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ) :
    r.unop ∈ Ring.jacobson (ExampleAlg K n) := by
  rw [← Ideal.jacobson_bot] at hr ⊢
  rw [Ideal.mem_jacobson_iff] at hr ⊢
  intro y
  obtain ⟨z, hz⟩ := hr (op y)
  rw [Submodule.mem_bot, sub_eq_zero] at hz
  have hz' : z * (op y * r + 1) = 1 := by
    rwa [mul_add, mul_one, ← mul_assoc]
  have hright : (r.unop * y + 1) * z.unop = 1 := by
    have h := congr_arg MulOpposite.unop hz'
    simpa [unop_mul, unop_add, unop_one] using h
  let a := r.unop * y + 1
  let lmul : ExampleAlg K n →ₗ[K] ExampleAlg K n := LinearMap.mulLeft K a
  have hsurj : Function.Surjective lmul := fun u ↦ ⟨z.unop * u, by
    change a * (z.unop * u) = u
    rw [← mul_assoc, hright, one_mul]⟩
  have hinj : Function.Injective lmul :=
    (LinearMap.injective_iff_surjective (f := lmul)).mpr hsurj
  have hleft : z.unop * a = 1 := by
    apply hinj
    change a * (z.unop * a) = a * 1
    rw [← mul_assoc, hright, one_mul, mul_one]
  refine ⟨1 - y * z.unop * r.unop, ?_⟩
  rw [Submodule.mem_bot, sub_eq_zero]
  have h1 : (1 - y * z.unop * r.unop) * y * r.unop + (1 - y * z.unop * r.unop) =
      1 + y * r.unop - y * (z.unop * (r.unop * y + 1)) * r.unop := by
    simp only [sub_mul, one_mul, mul_add, add_mul, mul_one, mul_assoc]
    rw [sub_add_eq_add_sub, add_sub_assoc]
    abel_nf
  rw [h1, hleft, mul_one, add_sub_cancel_right]

private lemma op_mem_jacobson_of_mem {r : ExampleAlg K n}
    (hr : r ∈ Ring.jacobson (ExampleAlg K n)) :
    op r ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ := by
  rw [← Ideal.jacobson_bot] at hr ⊢
  rw [Ideal.mem_jacobson_iff] at hr ⊢
  intro y
  obtain ⟨z, hz⟩ := hr y.unop
  rw [Submodule.mem_bot, sub_eq_zero] at hz
  have hz' : z * (y.unop * r + 1) = 1 := by
    rwa [mul_add, mul_one, ← mul_assoc]
  let a := y.unop * r + 1
  let lmul : ExampleAlg K n →ₗ[K] ExampleAlg K n := LinearMap.mulLeft K a
  have hinj : Function.Injective lmul := fun u₁ u₂ hu ↦ by
    have hmul : z * (a * u₁) = z * (a * u₂) := congr_arg (z * ·) hu
    change z * (a * u₁) = z * (a * u₂) at hmul
    rw [← mul_assoc, ← mul_assoc, hz', one_mul, one_mul] at hmul
    exact hmul
  have hsurj : Function.Surjective lmul :=
    (LinearMap.injective_iff_surjective (f := lmul)).mp hinj
  obtain ⟨w, hw⟩ := hsurj 1
  have hright : a * w = 1 := hw
  have hleft_op : op w * (op r * y + 1) = 1 := by
    apply unop_injective
    simpa [MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_one, a] using hright
  refine ⟨1 - y * op w * op r, ?_⟩
  rw [Submodule.mem_bot, sub_eq_zero]
  have h1 : (1 - y * op w * op r) * y * op r + (1 - y * op w * op r) =
      1 + y * op r - y * (op w * (op r * y + 1)) * op r := by
    simp only [sub_mul, one_mul, mul_add, add_mul, mul_one, mul_assoc]
    abel_nf
  rw [h1, hleft_op, mul_one, add_sub_cancel_right]

private lemma op_jacobson_sq_eq_bot :
    Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ ^ 2 = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hmul_le : Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ * Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ ≤ ⊥ := by
    rw [Ideal.mul_le]
    intro a ha b hb
    rw [Submodule.mem_bot]
    have ha' : a.unop ∈ Ring.jacobson (ExampleAlg K n) :=
      unop_mem_jacobson_of_mem_op K n ha
    have hb' : b.unop ∈ Ring.jacobson (ExampleAlg K n) :=
      unop_mem_jacobson_of_mem_op K n hb
    have hmul : b.unop * a.unop ∈
        Ring.jacobson (ExampleAlg K n) * Ring.jacobson (ExampleAlg K n) :=
      Ideal.mul_mem_mul hb' ha'
    have hsq_le : Ring.jacobson (ExampleAlg K n) * Ring.jacobson (ExampleAlg K n) ≤ ⊥ := by
      have h := jacobson_exampleAlg_sq_eq_bot K n
      exact (ideal_pow_two_op (Ring.jacobson (ExampleAlg K n))).symm ▸ h.le
    exact unop_injective ((Submodule.mem_bot _).mp (hsq_le hmul))
  exact (ideal_pow_two_op (Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ)).le.trans hmul_le

private lemma op_mul_eq_zero_of_mem_jacobson {a b : (ExampleAlg K n)ᵐᵒᵖ}
    (ha : a ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ)
    (hb : b ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ) :
    a * b = 0 := by
  have hmul : a * b ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ * Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ :=
    Ideal.mul_mem_mul ha hb
  have hsq_le : Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ * Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ ≤ ⊥ := by
    have h := op_jacobson_sq_eq_bot K n
    exact (ideal_pow_two_op (Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ)).symm ▸ h.le
  exact (Submodule.mem_bot _).mp (hsq_le hmul)

private lemma syzygy_smul_jacobson_eq_zero
    [IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖ]
    (M : Type u) [AddCommGroup M] [Module (ExampleAlg K n)ᵐᵒᵖ M] :
    ∀ (k : ℕ) (z : syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1) M)
      (j : Ring.jacobson (ExampleAlg K n)),
      op j.1 • z = 0 := by
  intro k z j
  let w : syzygy1 (ExampleAlg K n)ᵐᵒᵖ (syzygy (ExampleAlg K n)ᵐᵒᵖ k M) :=
    syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ k M z
  have hw_jac : w.1 ∈ Module.jacobson (ExampleAlg K n)ᵐᵒᵖ (projCoverMod (ExampleAlg K n)ᵐᵒᵖ
      (syzygy (ExampleAlg K n)ᵐᵒᵖ k M)) :=
    (isProjectiveCover_projCoverMap (ExampleAlg K n)ᵐᵒᵖ
      (syzygy (ExampleAlg K n)ᵐᵒᵖ k M)).ker_le_jacobson w.2
  have hjac_le : Module.jacobson (ExampleAlg K n)ᵐᵒᵖ (projCoverMod (ExampleAlg K n)ᵐᵒᵖ
        (syzygy (ExampleAlg K n)ᵐᵒᵖ k M)) ≤
      Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ • (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ
        (projCoverMod (ExampleAlg K n)ᵐᵒᵖ (syzygy (ExampleAlg K n)ᵐᵒᵖ k M))) := by
    have _ := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top (ExampleAlg K n)ᵐᵒᵖ
      (projCoverMod (ExampleAlg K n)ᵐᵒᵖ (syzygy (ExampleAlg K n)ᵐᵒᵖ k M))
    have hker := IsSemisimpleModule.jacobson_le_ker (f := Submodule.mkQ
      (Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ • (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ
        (projCoverMod (ExampleAlg K n)ᵐᵒᵖ (syzygy (ExampleAlg K n)ᵐᵒᵖ k M)))))
    rwa [Submodule.ker_mkQ] at hker
  have hw_mem : w.1 ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ •
      (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ (projCoverMod (ExampleAlg K n)ᵐᵒᵖ
        (syzygy (ExampleAlg K n)ᵐᵒᵖ k M))) := hjac_le hw_jac
  have hj_op : op j.1 ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ :=
    op_mem_jacobson_of_mem K n j.2
  have hw0 : op j.1 • w = 0 := by
    apply Subtype.ext
    change op j.1 • w.1 = 0
    refine Submodule.smul_induction_on hw_mem
      (fun r hr p _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
    rw [← mul_smul, op_mul_eq_zero_of_mem_jacobson K n hj_op hr, zero_smul]
  apply (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ k M).injective
  rw [map_smul, map_zero]
  exact hw0

private lemma syzygy_smul_idem_step
    [IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖ]
    (M : Type u) [AddCommGroup M] [Module (ExampleAlg K n)ᵐᵒᵖ M]
    (k : ℕ) (v : ExampleVertex n)
    (hout : ∀ (w : ExampleVertex n) (_ : v ⟶ w)
      (y : syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1) M),
      op (exampleIdem K n w) • y = 0)
    (z : syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 2) M) :
    op (exampleIdem K n v) • z = 0 := by
  let Y := syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1) M
  let P := projCoverMod (ExampleAlg K n)ᵐᵒᵖ Y
  let π := projCoverMap (ExampleAlg K n)ᵐᵒᵖ Y
  let w : syzygy1 (ExampleAlg K n)ᵐᵒᵖ Y := syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1) M z
  have hjac_le : ∀ (X : Type u) [AddCommGroup X] [Module (ExampleAlg K n)ᵐᵒᵖ X],
      Module.jacobson (ExampleAlg K n)ᵐᵒᵖ X ≤
        Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ • (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ X) := by
    intro X _ _
    have _ := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top (ExampleAlg K n)ᵐᵒᵖ X
    have hker := IsSemisimpleModule.jacobson_le_ker
      (f := Submodule.mkQ (Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ •
        (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ X)))
    rwa [Submodule.ker_mkQ] at hker
  have hw_mem : w.1 ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ • (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ P) :=
    hjac_le P ((isProjectiveCover_projCoverMap (ExampleAlg K n)ᵐᵒᵖ Y).ker_le_jacobson w.2)
  have hw0 : op (exampleIdem K n v) • w = 0 := by
    apply Subtype.ext
    change op (exampleIdem K n v) • w.1 = 0
    refine Submodule.smul_induction_on hw_mem
      (fun r hr p _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
    rw [← mul_smul]
    have hr_unop : r.unop ∈ Ring.jacobson (ExampleAlg K n) :=
      unop_mem_jacobson_of_mem_op K n hr
    have hcoeff0 := (mem_jacobson_exampleAlg_iff K n r.unop).mp hr_unop
    have hmul_r : op (exampleIdem K n v) * r =
        op (∑ e : Σ u w : ExampleVertex n, u ⟶ w,
          if e.1 = v then
            (exampleBasis K n).repr r.unop (Sum.inr e) • exampleArrowElem K n e.2.2
          else 0) := by
      apply unop_injective
      change r.unop * exampleIdem K n v = _
      conv_lhs => rw [decompose_exampleAlg K n r.unop]
      simp only [hcoeff0, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1 = v
      · subst he
        simp [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleIdem_self]
      · simp [he, Algebra.smul_mul_assoc,
          exampleArrowElem_mul_exampleIdem_of_ne K n e.2.2 (Ne.symm he)]
    have heq_sum : op (exampleIdem K n v) * r =
        ∑ e : Σ u w : ExampleVertex n, u ⟶ w,
          op (if e.1 = v then
            (exampleBasis K n).repr r.unop (Sum.inr e) • exampleArrowElem K n e.2.2
          else 0) :=
      hmul_r.trans (by simp)
    rw [heq_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with he
    · subst he
      have hsmul_op : op (((exampleBasis K n).repr r.unop (Sum.inr e)) •
          exampleArrowElem K n e.2.2) =
          op (algebraMap K (ExampleAlg K n) ((exampleBasis K n).repr r.unop (Sum.inr e))) *
            op (exampleArrowElem K n e.2.2) := by
        rw [Algebra.smul_def, Algebra.commutes, op_mul]
      rw [hsmul_op, mul_smul]
      have hfactor : op (exampleArrowElem K n e.2.2) =
          op (exampleArrowElem K n e.2.2) * op (exampleIdem K n e.2.1) := by
        apply unop_injective
        change exampleArrowElem K n e.2.2 = exampleIdem K n e.2.1 * exampleArrowElem K n e.2.2
        exact (exampleIdem_mul_exampleArrowElem_self K n e.2.2).symm
      rw [hfactor, mul_smul]
      have hker_p : op (exampleIdem K n e.2.1) • p ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_smul]
        exact hout e.2.1 e.2.2 (π p)
      have hmem_jac : op (exampleIdem K n e.2.1) • p ∈
          Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ • (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ P) :=
        hjac_le P ((isProjectiveCover_projCoverMap (ExampleAlg K n)ᵐᵒᵖ Y).ker_le_jacobson hker_p)
      have harr_jac : op (exampleArrowElem K n e.2.2) ∈ Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ :=
        op_mem_jacobson_of_mem K n (exampleArrowElem_mem_jacobson K n e.2.2)
      have hkill : op (exampleArrowElem K n e.2.2) • (op (exampleIdem K n e.2.1) • p) = 0 := by
        refine Submodule.smul_induction_on hmem_jac
          (fun s hs q _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
        rw [← mul_smul, op_mul_eq_zero_of_mem_jacobson K n harr_jac hs, zero_smul]
      rw [hkill, smul_zero]
    · simp
  apply (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1) M).injective
  rw [map_smul, map_zero]
  exact hw0

private lemma mul_loop_eq_zero_implies_coeff_zero (v : ExampleVertex n) (loop : v ⟶ v)
    (a : ExampleAlg K n) (ha : a * exampleArrowElem K n loop = 0) :
    (exampleBasis K n).repr a (Sum.inl v) = 0 := by
  by_contra hc_ne
  have hdec := decompose_exampleAlg K n a
  have hprod : a * exampleArrowElem K n loop =
      (exampleBasis K n).repr a (Sum.inl v) • exampleArrowElem K n loop := by
    conv_lhs => rw [hdec]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have hs1 : ∑ w : ExampleVertex n,
        ((exampleBasis K n).repr a (Sum.inl w) • exampleIdem K n w) *
          exampleArrowElem K n loop =
        (exampleBasis K n).repr a (Sum.inl v) • exampleArrowElem K n loop := by
      rw [Finset.sum_eq_single v]
      · rw [Algebra.smul_mul_assoc, exampleIdem_mul_exampleArrowElem_self]
      · intro w _ hw
        rw [Algebra.smul_mul_assoc,
          exampleIdem_mul_exampleArrowElem_of_ne K n loop hw, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hs2 : ∑ e : Σ w₁ w₂ : ExampleVertex n, w₁ ⟶ w₂,
        ((exampleBasis K n).repr a (Sum.inr e) • exampleArrowElem K n e.2.2) *
          exampleArrowElem K n loop = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleArrowElem, smul_zero]
    rw [hs1, hs2, add_zero]
  rw [ha] at hprod
  exact smul_ne_zero hc_ne (exampleArrowElem_ne_zero K n loop) hprod.symm

private lemma repr_mul_exampleIdem_of_ne (u v : ExampleVertex n) (hv : v ≠ u)
    (b : ExampleAlg K n) :
    (exampleBasis K n).repr (b * exampleIdem K n u) (Sum.inl v) = 0 := by
  classical
  let eval : ExampleAlg K n →+ K :=
    (Finsupp.applyAddHom (Sum.inl v)).comp (exampleBasis K n).repr.toAddMonoidHom
  change eval (b * exampleIdem K n u) = 0
  have hdec := decompose_exampleAlg K n b
  conv_lhs => rw [hdec]
  rw [add_mul, Finset.sum_mul, Finset.sum_mul, map_add, map_sum, map_sum]
  have hs1 : ∑ w : ExampleVertex n,
      eval (((exampleBasis K n).repr b (Sum.inl w) • exampleIdem K n w) *
        exampleIdem K n u) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w = u
    · subst w
      rw [Algebra.smul_mul_assoc, exampleIdem_mul_self]
      change ((exampleBasis K n).repr
        ((exampleBasis K n).repr b (Sum.inl u) • exampleIdem K n u)) (Sum.inl v) = 0
      rw [map_smul, Finsupp.smul_apply, ← exampleBasis_inl, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Sum.inl_injective.ne hv), smul_zero]
    · rw [Algebra.smul_mul_assoc, exampleIdem_mul_of_ne K n hw, smul_zero, map_zero]
  have hs2 : ∑ e : Σ w₁ w₂ : ExampleVertex n, w₁ ⟶ w₂,
      eval (((exampleBasis K n).repr b (Sum.inr e) • exampleArrowElem K n e.2.2) *
        exampleIdem K n u) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rcases e with ⟨w₁, w₂, arr⟩
    by_cases he : w₁ = u
    · subst w₁
      rw [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleIdem_self]
      change ((exampleBasis K n).repr
        ((exampleBasis K n).repr b (Sum.inr ⟨u, w₂, arr⟩) • exampleArrowElem K n arr))
        (Sum.inl v) = 0
      rw [map_smul, Finsupp.smul_apply,
        ← exampleBasis_inr K n ⟨u, w₂, arr⟩, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Sum.inr_ne_inl.symm), smul_zero]
    · rw [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleIdem_of_ne K n arr (Ne.symm he),
        smul_zero, map_zero]
  rw [hs1, hs2, add_zero]

private lemma syzygy_smul_idem_loop_eq_zero_of_le
    [IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖ]
    (M : ModuleCat.{u} (ExampleAlg K n)ᵐᵒᵖ) {d : ℕ} (hd : HasProjectiveDimensionLE M d)
    (v : ExampleVertex n) (loop : v ⟶ v) (k : ℕ)
    (z : syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1) M) :
    op (exampleIdem K n v) • z = 0 := by
  by_contra hne
  have hstep : ∀ t : ℕ, ∃ y : syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M,
      op (exampleIdem K n v) • y ≠ 0 := by
    intro t
    induction t with
    | zero => exact ⟨z, hne⟩
    | succ t ih =>
      obtain ⟨y, hy⟩ := ih
      let Y := syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M
      let P := projCoverMod (ExampleAlg K n)ᵐᵒᵖ Y
      let π := projCoverMap (ExampleAlg K n)ᵐᵒᵖ Y
      obtain ⟨p, hp⟩ := (isProjectiveCover_projCoverMap (ExampleAlg K n)ᵐᵒᵖ Y).surjective y
      have h_loop_ker : op (exampleArrowElem K n loop) • p ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_smul, hp]
        let y' : syzygy (ExampleAlg K n)ᵐᵒᵖ ((k + t) + 1) M :=
          syzygyEquivOfEq (ExampleAlg K n)ᵐᵒᵖ (by omega : k + 1 + t = (k + t) + 1) M y
        have h0 : op (exampleArrowElem K n loop) • y' = 0 :=
          syzygy_smul_jacobson_eq_zero K n M (k + t) y'
            ⟨exampleArrowElem K n loop, exampleArrowElem_mem_jacobson K n _⟩
        apply (syzygyEquivOfEq (ExampleAlg K n)ᵐᵒᵖ (by omega : k + 1 + t = (k + t) + 1) M).injective
        rw [map_smul, map_zero]
        exact h0
      have h_loop_ne : op (exampleArrowElem K n loop) • p ≠ 0 := by
        intro hq0
        have hp_idem_not_jac : op (exampleIdem K n v) • p ∉
            Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ • (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ P) := by
          intro hmem
          have hπ0 : π (op (exampleIdem K n v) • p) = 0 := by
            refine Submodule.smul_induction_on hmem
              (fun s hs q _ ↦ ?_) (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
            rw [map_smul]
            let q' : syzygy (ExampleAlg K n)ᵐᵒᵖ ((k + t) + 1) M :=
              syzygyEquivOfEq (ExampleAlg K n)ᵐᵒᵖ (by omega : k + 1 + t = (k + t) + 1) M (π q)
            have h0 : op s.unop • q' = 0 :=
              syzygy_smul_jacobson_eq_zero K n M (k + t) q'
                ⟨s.unop, unop_mem_jacobson_of_mem_op K n hs⟩
            apply (syzygyEquivOfEq (ExampleAlg K n)ᵐᵒᵖ
              (by omega : k + 1 + t = (k + t) + 1) M).injective
            rw [map_smul, map_zero]
            simpa [op_unop] using h0
          rw [map_smul, hp] at hπ0
          exact hy hπ0
        have hP_proj : Module.Projective (ExampleAlg K n)ᵐᵒᵖ P :=
          (isProjectiveCover_projCoverMap (ExampleAlg K n)ᵐᵒᵖ Y).projective
        obtain ⟨sec, hsec⟩ := Module.projective_def.mp hP_proj
        let ret : (P →₀ (ExampleAlg K n)ᵐᵒᵖ) →ₗ[(ExampleAlg K n)ᵐᵒᵖ] P :=
          Finsupp.linearCombination (ExampleAlg K n)ᵐᵒᵖ id
        have hcoord_jac : ∀ u : P,
            (sec (op (exampleIdem K n v) • p) u).unop ∈
              Ring.jacobson (ExampleAlg K n) := fun u ↦ by
          rw [mem_jacobson_exampleAlg_iff]
          intro w
          by_cases hw : w = v
          · subst w
            have h0 : (op (exampleArrowElem K n loop) •
                sec (op (exampleIdem K n v) • p)) u = 0 := by
              have hmul_loop : op (exampleArrowElem K n loop) *
                  op (exampleIdem K n v) = op (exampleArrowElem K n loop) := by
                apply unop_injective
                change exampleIdem K n v * exampleArrowElem K n loop =
                  exampleArrowElem K n loop
                exact exampleIdem_mul_exampleArrowElem_self K n loop
              have h1 : op (exampleArrowElem K n loop) •
                  (op (exampleIdem K n v) • p) = 0 := by
                rw [← mul_smul, hmul_loop, hq0]
              have h2 := (sec.map_smul (op (exampleArrowElem K n loop))
                (op (exampleIdem K n v) • p)).symm
              rw [h1, map_zero] at h2
              rw [h2, Finsupp.coe_zero, Pi.zero_apply]
            rw [Finsupp.smul_apply, smul_eq_mul] at h0
            exact mul_loop_eq_zero_implies_coeff_zero K n v loop _
              (congr_arg MulOpposite.unop h0)
          · have hright : sec (op (exampleIdem K n v) • p) u =
                op (exampleIdem K n v) • sec p u := by
              rw [sec.map_smul, Finsupp.smul_apply]
            have hunop : (sec (op (exampleIdem K n v) • p) u).unop =
                (sec p u).unop * exampleIdem K n v := by
              rw [hright]; rfl
            rw [hunop]
            exact repr_mul_exampleIdem_of_ne K n v w hw (sec p u).unop
        have hsec_mem : sec (op (exampleIdem K n v) • p) ∈
            Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ •
              (⊤ : Submodule (ExampleAlg K n)ᵐᵒᵖ (P →₀ (ExampleAlg K n)ᵐᵒᵖ)) := by
          rw [← Finsupp.sum_single (sec (op (exampleIdem K n v) • p)), Finsupp.sum]
          refine Submodule.sum_mem _ fun u _ ↦ ?_
          rw [← Finsupp.smul_single_one]
          have hjac_op : sec (op (exampleIdem K n v) • p) u ∈
              Ring.jacobson (ExampleAlg K n)ᵐᵒᵖ :=
            op_mem_jacobson_of_mem K n (hcoord_jac u)
          exact Submodule.smul_mem_smul hjac_op Submodule.mem_top
        have hmap := Submodule.mem_map_of_mem (f := ret) hsec_mem
        rw [hsec _, Submodule.map_smul''] at hmap
        exact hp_idem_not_jac (Submodule.smul_le.mpr
          (fun r hr q _ ↦ Submodule.smul_mem_smul hr Submodule.mem_top) hmap)
      let y1 : syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t + 1) M :=
        (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M).symm
          ⟨op (exampleArrowElem K n loop) • p, h_loop_ker⟩
      refine ⟨y1, fun hy1 ↦ ?_⟩
      let w1 : syzygy1 (ExampleAlg K n)ᵐᵒᵖ Y :=
        ⟨op (exampleArrowElem K n loop) • p, h_loop_ker⟩
      have hact_eq : op (exampleIdem K n v) • w1 = w1 := by
        apply Subtype.ext
        change op (exampleIdem K n v) • (op (exampleArrowElem K n loop) • p) =
          op (exampleArrowElem K n loop) • p
        rw [← mul_smul]
        have hmul : op (exampleIdem K n v) * op (exampleArrowElem K n loop) =
            op (exampleArrowElem K n loop) := by
          apply unop_injective
          change exampleArrowElem K n loop * exampleIdem K n v =
            exampleArrowElem K n loop
          exact exampleArrowElem_mul_exampleIdem_self K n loop
        rw [hmul]
      have hzero_symm : (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M).symm w1 = 0 := by
        calc (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M).symm w1
            = (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M).symm
                (op (exampleIdem K n v) • w1) := by
              rw [hact_eq]
          _ = op (exampleIdem K n v) • y1 :=
              (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M).symm.map_smul _ _
          _ = 0 := hy1
      have hzero_w := (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (k + 1 + t) M).symm.injective
        (hzero_symm.trans (map_zero _).symm)
      exact h_loop_ne (congr_arg Subtype.val hzero_w)
  obtain ⟨y_d, hy_d⟩ := hstep d
  have hsub : Subsingleton (syzygy (ExampleAlg K n)ᵐᵒᵖ (d + 1) M) :=
    syzygy_subsingleton_of_hasProjectiveDimensionLE d (M : Type u) hd
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : d + 1 ≤ k + 1 + d)
  have hsub_shift : Subsingleton (syzygy (ExampleAlg K n)ᵐᵒᵖ (k + 1 + d) M) := by
    have hshift : ∀ a : ℕ, Subsingleton (syzygy (ExampleAlg K n)ᵐᵒᵖ (d + 1 + a) M) := by
      intro a
      induction a with
      | zero => exact hsub
      | succ a iha =>
        have _ : Module.Projective (ExampleAlg K n)ᵐᵒᵖ
            (syzygy (ExampleAlg K n)ᵐᵒᵖ (d + 1 + a) M) :=
          Module.Projective.of_equiv
            (LinearEquiv.ofSubsingleton (PUnit.{u + 1}) _)
        exact (syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ (d + 1 + a) M).toEquiv.subsingleton_congr.mpr
          (syzygy1_subsingleton_of_projective (ExampleAlg K n)ᵐᵒᵖ
            (M := syzygy (ExampleAlg K n)ᵐᵒᵖ (d + 1 + a) M))
    exact (syzygyEquivOfEq (ExampleAlg K n)ᵐᵒᵖ hr M).toEquiv.subsingleton_congr.mpr (hshift r)
  exact hy_d (hsub_shift.elim _ _)

private lemma syzygy_smul_idem_top_eq_zero_of_lt
    [IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖ]
    (M : ModuleCat.{u} (ExampleAlg K n)ᵐᵒᵖ) {d : ℕ} (hd : HasProjectiveDimensionLE M d) :
    ∀ (r : ℕ) (k : Fin n), k.val < r →
      ∀ (z : syzygy (ExampleAlg K n)ᵐᵒᵖ (r + 1) M),
        op (exampleIdem K n (.top k)) • z = 0
  | 0, k, hk, _ => absurd hk (Nat.not_lt_zero _)
  | r + 1, k, hk, z => by
    refine syzygy_smul_idem_step K n M r (.top k) (fun w a y ↦ ?_) z
    cases w with
    | top j =>
      obtain ⟨hj⟩ := a
      have hj_lt : j.val < r := by omega
      exact syzygy_smul_idem_top_eq_zero_of_lt M hd r j hj_lt y
    | bot =>
      exact syzygy_smul_idem_loop_eq_zero_of_le K n M hd .bot exampleLoop r y

private lemma hasProjectiveDimensionLE_of_syzygy_subsingleton {S : Type u} [Ring S]
    [IsSemiprimaryRing S] :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module S M],
      Subsingleton (syzygy S (d + 1) M) →
      HasProjectiveDimensionLE (ModuleCat.of S M) d
  | 0, M, _, _, hsub => by
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S (syzygyZeroEquiv S M)
    have h01 : syzygy S 1 M ≃ₗ[S] syzygy1 S M := (syzygySuccEquiv S 0 M).trans e1
    have hsub1 : Subsingleton (syzygy1 S M) := h01.symm.injective.subsingleton
    have hker : LinearMap.ker (projCoverMap S M) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      exact congr_arg Subtype.val (hsub1.elim (⟨z, hz⟩ : syzygy1 S M) 0)
    have e : projCoverMod S M ≃ₗ[S] M :=
      LinearEquiv.ofBijective (projCoverMap S M)
        ⟨LinearMap.ker_eq_bot.mp hker, (isProjectiveCover_projCoverMap S M).surjective⟩
    have hM : Module.Projective S M := Module.Projective.of_equiv e
    exact (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of S M)).mp
      ((IsProjective.iff_projective M).mp hM)
  | d + 1, M, _, _, hsub => by
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S (syzygyZeroEquiv S M)
    have h01 : syzygy S 1 M ≃ₗ[S] syzygy1 S M :=
      (syzygySuccEquiv S 0 M).trans e1
    obtain ⟨e⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv S (d + 1) h01
    obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv S (d + 1) 1 M
    have heq : syzygy S (d + 2) M ≃ₗ[S] syzygy S (d + 1) (syzygy1 S M) :=
      (syzygyEquivOfEq S (by omega : d + 2 = (d + 1) + 1) M).trans (eadd.trans e)
    have hsub1 : Subsingleton (syzygy S (d + 1) (syzygy1 S M)) := heq.symm.injective.subsingleton
    have hker := hasProjectiveDimensionLE_of_syzygy_subsingleton d (syzygy1 S M) hsub1
    exact ((projCoverMap S M).hasProjectiveDimensionLE_succ_iff_ker
      (isProjectiveCover_projCoverMap S M).surjective d).mpr hker

/-- For the `(n + 1)`-vertex radical-square-zero algebra `ExampleAlg K n` (`1 ≤ n`),
`Findim Λ = n`. -/
theorem exampleAlg_FindimRight_eq (hn : 1 ≤ n) :
    FindimRight.{u, u} (ExampleAlg K n) = (n : WithBot ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun M ↦ iSup_le fun hfin ↦ ?_
    obtain ⟨d, hd⟩ : ∃ d : ℕ, projectiveDimension M ≤ (d : ℕ) := by
      induction hpd : projectiveDimension M using WithBot.recBotCoe with
      | bot => exact ⟨0, bot_le⟩
      | coe k =>
        induction k with
        | top => exact absurd hpd hfin
        | coe k => exact ⟨k, le_rfl⟩
    have hle_d : HasProjectiveDimensionLE M d := (projectiveDimension_le_iff M d).mp hd
    have _ : IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (ExampleAlg K n)).mpr
        (isSemiprimaryRing_exampleAlg K n)
    have hsub : Subsingleton (syzygy (ExampleAlg K n)ᵐᵒᵖ (n + 1) M) := by
      refine ⟨fun z₁ z₂ ↦ ?_⟩
      suffices h0 : ∀ z : syzygy (ExampleAlg K n)ᵐᵒᵖ (n + 1) M, z = 0 by
        rw [h0 z₁, h0 z₂]
      intro z
      calc z = (1 : (ExampleAlg K n)ᵐᵒᵖ) • z := (one_smul _ z).symm
        _ = (∑ v : ExampleVertex n, op (exampleIdem K n v)) • z := by
            congr 1
            apply unop_injective
            change (1 : ExampleAlg K n) = unop (∑ v : ExampleVertex n, op (exampleIdem K n v))
            rw [← sum_exampleIdem K n]
            simp
        _ = ∑ v : ExampleVertex n, op (exampleIdem K n v) • z := Finset.sum_smul
        _ = 0 := by
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            cases v with
            | top k => exact syzygy_smul_idem_top_eq_zero_of_lt K n M hle_d n k k.isLt z
            | bot =>
              exact syzygy_smul_idem_loop_eq_zero_of_le K n M hle_d .bot exampleLoop n z
    have hle : HasProjectiveDimensionLE M n :=
      hasProjectiveDimensionLE_of_syzygy_subsingleton n (M : Type u) hsub
    exact (projectiveDimension_le_iff M n).mpr hle
  · exact le_trans (exampleAlg_findimRight_ge K n hn)
      (findimRight_le_FindimRight.{u, u} (ExampleAlg K n))

/-- For the `(n + 1)`-vertex radical-square-zero algebra `ExampleAlg K n` (`1 ≤ n`),
`findim Λ = n`. -/
theorem exampleAlg_findimRight_eq (hn : 1 ≤ n) :
    findimRight.{u, u} (ExampleAlg K n) = (n : WithBot ℕ∞) :=
  le_antisymm
    (le_trans (findimRight_le_FindimRight.{u, u} (ExampleAlg K n))
      (exampleAlg_FindimRight_eq K n hn).le)
    (exampleAlg_findimRight_ge K n hn)

private lemma decompose_exampleProjRight_bot (hn : 1 ≤ n)
    (p : ExampleProjRight K n .bot) :
    p.1.unop =
      (exampleBasis K n).repr p.1.unop (Sum.inl .bot) • exampleIdem K n .bot +
      (exampleBasis K n).repr p.1.unop
        (Sum.inr ⟨.bot, .bot, exampleLoop⟩) •
        exampleArrowElem K n exampleLoop +
      (exampleBasis K n).repr p.1.unop
        (Sum.inr ⟨.top ⟨0, hn⟩, .bot, exampleVert hn⟩) •
        exampleArrowElem K n (exampleVert hn) := by
  classical
  let eLoop : Σ u w : ExampleVertex n, u ⟶ w := ⟨.bot, .bot, exampleLoop⟩
  let eVert : Σ u w : ExampleVertex n, u ⟶ w := ⟨.top ⟨0, hn⟩, .bot, exampleVert hn⟩
  have hne_ev : eVert ∈ Finset.univ.erase eLoop :=
    Finset.mem_erase.mpr ⟨(fun h ↦ by cases congr_arg Sigma.fst h), Finset.mem_univ _⟩
  have hdec := decompose_exampleProjRight K n .bot p
  conv_lhs =>
    rw [hdec, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ eLoop),
      ← Finset.add_sum_erase (Finset.univ.erase eLoop) _ hne_ev]
  have hrest : ∑ e ∈ (Finset.univ.erase eLoop).erase eVert,
      (if e.2.1 = .bot then
        (exampleBasis K n).repr p.1.unop (Sum.inr e) • exampleArrowElem K n e.2.2
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun ⟨u, w, b⟩ hb ↦ ?_
    split_ifs with hw
    · dsimp only at hw
      subst w
      simp only [Finset.mem_erase, ne_eq] at hb
      cases u with
      | top j =>
        obtain ⟨hj⟩ := b
        have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
        subst j
        exact absurd rfl hb.1
      | bot =>
        cases b
        exact absurd rfl hb.2.1
    · rfl
  rw [hrest, add_zero]
  simp only [eLoop, eVert, ↓reduceIte, add_assoc]

/-- For the `(n + 1)`-vertex radical-square-zero algebra `ExampleAlg K n` (`1 ≤ n`),
`gldim Λ = ⊤`. -/
theorem exampleAlg_gldimRight_eq_top (hn : 1 ≤ n) :
    gldimRight.{u, u} (ExampleAlg K n) = ⊤ := by
  rw [eq_top_iff]
  have _ : IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (ExampleAlg K n)).mpr
      (isSemiprimaryRing_exampleAlg K n)
  let eLoop : Σ u w : ExampleVertex n, u ⟶ w := ⟨.bot, .bot, exampleLoop⟩
  let eVert : Σ u w : ExampleVertex n, u ⟶ w := ⟨.top ⟨0, hn⟩, .bot, exampleVert hn⟩
  have hloop_ds : IsDirectSummand (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)
      (LinearMap.ker (exampleProjToSimple K n .bot)) := by
    let s : ExampleSimpleRight K n .bot →ₗ[(ExampleAlg K n)ᵐᵒᵖ]
        LinearMap.ker (exampleProjToSimple K n .bot) :=
      (arrowElemToSimple K n .bot .bot exampleLoop).codRestrict _ fun c ↦ by
        rw [LinearMap.mem_ker]
        apply ExampleSimpleRight.ext
        change (exampleBasis K n).repr (c.val • exampleArrowElem K n exampleLoop)
          (Sum.inl .bot) = 0
        rw [map_smul, Finsupp.smul_apply,
          ← exampleBasis_inr K n eLoop,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne Sum.inr_ne_inl.symm, smul_zero]
    let r : LinearMap.ker (exampleProjToSimple K n .bot) →ₗ[(ExampleAlg K n)ᵐᵒᵖ]
        ExampleSimpleRight K n .bot :=
      { toFun := fun p ↦ ⟨(exampleBasis K n).repr p.1.1.unop (Sum.inr eLoop)⟩
        map_add' := fun p q ↦ ExampleSimpleRight.ext (by
          change (exampleBasis K n).repr (p.1.1.unop + q.1.1.unop) (Sum.inr eLoop) =
            (exampleBasis K n).repr p.1.1.unop (Sum.inr eLoop) +
            (exampleBasis K n).repr q.1.1.unop (Sum.inr eLoop)
          rw [map_add, Finsupp.add_apply])
        map_smul' := fun a p ↦ ExampleSimpleRight.ext (by
          classical
          rw [RingHom.id_apply]
          have hdec := decompose_exampleProjRight_bot K n hn p.1
          have hp0 : (exampleBasis K n).repr p.1.1.unop (Sum.inl .bot) = 0 :=
            congr_arg ExampleSimpleRight.val p.2
          rw [hp0, zero_smul, zero_add] at hdec
          have hmul_a : (a • p.1.1).unop =
              ((exampleBasis K n).repr a.unop (Sum.inl .bot) *
                (exampleBasis K n).repr p.1.1.unop (Sum.inr eLoop)) •
                exampleArrowElem K n exampleLoop +
              ((exampleBasis K n).repr a.unop (Sum.inl (.top ⟨0, hn⟩)) *
                (exampleBasis K n).repr p.1.1.unop (Sum.inr eVert)) •
                exampleArrowElem K n (exampleVert hn) := by
            change p.1.1.unop * a.unop = _
            conv_lhs => rw [hdec, add_mul]
            congr 1
            · exact (congr_arg (fun q : ExampleProjRight K n .bot ↦ q.1.unop)
                ((arrowElemToSimple K n .bot .bot exampleLoop).map_smul a
                  ⟨(exampleBasis K n).repr p.1.1.unop (Sum.inr eLoop)⟩)).symm
            · exact (congr_arg (fun q : ExampleProjRight K n .bot ↦ q.1.unop)
                ((arrowElemToSimple K n (.top ⟨0, hn⟩) .bot (exampleVert hn)).map_smul a
                  ⟨(exampleBasis K n).repr p.1.1.unop (Sum.inr eVert)⟩)).symm
          change (exampleBasis K n).repr (a • p.1.1).unop (Sum.inr eLoop) = _
          rw [hmul_a, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
            Finsupp.smul_apply, ← exampleBasis_inr K n eLoop, ← exampleBasis_inr K n eVert,
            Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (fun h ↦ by cases congr_arg Sigma.fst (Sum.inr.inj h)),
            smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
          rfl) }
    refine ⟨s, r, LinearMap.ext fun c ↦ ExampleSimpleRight.ext ?_⟩
    change (exampleBasis K n).repr (c.val • exampleArrowElem K n exampleLoop)
      (Sum.inr eLoop) = c.val
    rw [map_smul, Finsupp.smul_apply, ← exampleBasis_inr K n eLoop,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hcov_bot : TauCeti.IsProjectiveCover (exampleProjToSimple K n .bot) := by
    classical
    rw [TauCeti.isProjectiveCover_iff_forall_surjective
      (exampleProjToSimple_surjective K n .bot)]
    intro P' _ _ h hcomp p'
    let p₀ : ExampleProjRight K n .bot := ⟨op (exampleIdem K n .bot),
      (mem_exampleProjRight_iff K n .bot _).mpr (exampleIdem_mul_self K n .bot)⟩
    obtain ⟨q₀, hq₀⟩ := hcomp ⟨1⟩
    have hcoeff : (exampleBasis K n).repr (h q₀).1.unop (Sum.inl .bot) = 1 :=
      congr_arg ExampleSimpleRight.val hq₀
    have hsum_hq := decompose_exampleProjRight_bot K n hn (h q₀)
    rw [hcoeff, one_smul] at hsum_hq
    let c₁ : K := (exampleBasis K n).repr (h q₀).1.unop (Sum.inr eLoop)
    let c₂ : K := (exampleBasis K n).repr (h q₀).1.unop (Sum.inr eVert)
    let u : ExampleAlg K n := (1 : ExampleAlg K n) -
      c₁ • exampleArrowElem K n exampleLoop -
      c₂ • exampleArrowElem K n (exampleVert hn)
    have hq_inv : h (op u • q₀) = p₀ := by
      apply Subtype.ext
      apply unop_injective
      have hmap := congr_arg (fun q : ExampleProjRight K n .bot ↦ q.1.unop)
        (h.map_smul (op u) q₀)
      rw [hmap]
      change (h q₀).1.unop * u = p₀.1.unop
      rw [hsum_hq]
      simp only [u, c₁, c₂, mul_sub, mul_one, add_mul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, exampleIdem_mul_exampleArrowElem_self,
        exampleArrowElem_mul_exampleArrowElem, smul_zero, add_zero]
      change _ = exampleIdem K n .bot
      abel
    refine ⟨op (p'.1.unop) • (op u • q₀), ?_⟩
    rw [h.map_smul, hq_inv]
    apply Subtype.ext
    apply unop_injective
    change exampleIdem K n .bot * p'.1.unop = p'.1.unop
    exact (mem_exampleProjRight_iff K n .bot p'.1).mp p'.2
  obtain ⟨ecov⟩ := syzygy1_nonempty_linearEquiv_of_isProjectiveCover
    (S := (ExampleAlg K n)ᵐᵒᵖ) (M := ExampleSimpleRight K n .bot) hcov_bot
  have h1_ds : IsDirectSummand (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)
      (syzygy1 (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)) :=
    hloop_ds.of_linearEquiv_right ecov.symm
  have hm_ds : ∀ m : ℕ, IsDirectSummand (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)
      (syzygy (ExampleAlg K n)ᵐᵒᵖ m (ExampleSimpleRight K n .bot)) := by
    intro m
    induction m with
    | zero =>
      exact (IsDirectSummand.refl (ExampleAlg K n)ᵐᵒᵖ _).of_linearEquiv_right
        (syzygyZeroEquiv (ExampleAlg K n)ᵐᵒᵖ _).symm
    | succ m ih =>
      have hstep := syzygy_isDirectSummand_of_isDirectSummand (ExampleAlg K n)ᵐᵒᵖ 1 ih
      obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv (ExampleAlg K n)ᵐᵒᵖ
        (syzygyZeroEquiv (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot))
      have h01 : IsDirectSummand (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)
          (syzygy (ExampleAlg K n)ᵐᵒᵖ 1 (ExampleSimpleRight K n .bot)) :=
        h1_ds.of_linearEquiv_right ((syzygySuccEquiv (ExampleAlg K n)ᵐᵒᵖ 0 _).trans e1).symm
      obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv (ExampleAlg K n)ᵐᵒᵖ 1 m
        (ExampleSimpleRight K n .bot)
      have heq_m : syzygy (ExampleAlg K n)ᵐᵒᵖ (1 + m) (ExampleSimpleRight K n .bot) ≃ₗ[
          (ExampleAlg K n)ᵐᵒᵖ]
          syzygy (ExampleAlg K n)ᵐᵒᵖ (m + 1) (ExampleSimpleRight K n .bot) :=
        syzygyEquivOfEq (ExampleAlg K n)ᵐᵒᵖ (Nat.add_comm 1 m) _
      exact ((h01.trans hstep).of_linearEquiv_right eadd.symm).of_linearEquiv_right heq_m
  have hnot_proj : ¬ Module.Projective (ExampleAlg K n)ᵐᵒᵖ
      (ExampleSimpleRight K n .bot) := by
    intro hproj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (exampleProjToSimple K n .bot) LinearMap.id
      (exampleProjToSimple_surjective K n .bot)
    let oneS : ExampleSimpleRight K n .bot := ⟨1⟩
    have hcoeff : (exampleBasis K n).repr (s oneS).1.unop (Sum.inl .bot) = 1 :=
      congr_arg ExampleSimpleRight.val (LinearMap.congr_fun hs oneS)
    have hloop_act : (op (exampleArrowElem K n exampleLoop) • oneS) = 0 := by
      apply ExampleSimpleRight.ext
      rw [ExampleSimpleRight.val_smul, unop_op, ExampleSimpleRight.val_zero]
      change (exampleBasis K n).repr (exampleArrowElem K n exampleLoop)
        (Sum.inl .bot) * (1 : K) = 0
      rw [← exampleBasis_inr K n eLoop,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp), zero_mul]
    have hs_zero : (s oneS).1.unop * exampleArrowElem K n exampleLoop = 0 := by
      have hmap := congr_arg (fun p : ExampleProjRight K n .bot ↦ p.1.unop)
        (s.map_smul (op (exampleArrowElem K n exampleLoop)) oneS)
      rw [hloop_act, map_zero] at hmap
      exact hmap.symm
    have hdec := decompose_exampleProjRight K n .bot (s oneS)
    rw [hcoeff, one_smul] at hdec
    have hmul : (s oneS).1.unop * exampleArrowElem K n exampleLoop =
        exampleArrowElem K n exampleLoop := by
      conv_lhs => rw [hdec]
      rw [add_mul, exampleIdem_mul_exampleArrowElem_self, Finset.sum_mul]
      have hsum0 : ∑ e : Σ u w : ExampleVertex n, u ⟶ w,
          (if e.2.1 = .bot then
            (exampleBasis K n).repr (s oneS).1.unop (Sum.inr e) • exampleArrowElem K n e.2.2
          else 0) * exampleArrowElem K n exampleLoop = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        split_ifs with he
        · rw [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleArrowElem, smul_zero]
        · exact zero_mul _
      rw [hsum0, add_zero]
    rw [hs_zero] at hmul
    exact exampleArrowElem_ne_zero K n exampleLoop hmul.symm
  have hpd_top : projectiveDimension
      (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)) = ⊤ := by
    induction hpd : projectiveDimension
        (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)) using
        WithBot.recBotCoe with
    | bot =>
      have hzero : Limits.IsZero
          (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)) :=
        (projectiveDimension_eq_bot_iff _).mp hpd
      have hsub : Subsingleton (ExampleSimpleRight K n .bot) :=
        ModuleCat.isZero_iff_subsingleton.mp hzero
      exact absurd (congr_arg ExampleSimpleRight.val (hsub.elim ⟨0⟩ ⟨1⟩)) zero_ne_one
    | coe d =>
      induction d with
      | top => rfl
      | coe d =>
        have hle : HasProjectiveDimensionLE
            (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n .bot)) d :=
          (projectiveDimension_le_iff _ d).mp hpd.le
        have hproj_syz : Module.Projective (ExampleAlg K n)ᵐᵒᵖ
            (syzygy (ExampleAlg K n)ᵐᵒᵖ d (ExampleSimpleRight K n .bot)) :=
          syzygy_projective_of_hasProjectiveDimensionLE d (ExampleSimpleRight K n .bot) hle
        rcases hm_ds d with ⟨sec, ret, hret⟩
        exact absurd (Module.Projective.of_split sec ret hret) hnot_proj
  rw [← hpd_top]
  exact ModuleCat.projectiveDimension_le_globalDimension _

end RightUpperBounds

end Papers.arxiv_2406_00253
