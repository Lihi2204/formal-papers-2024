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

public import Papers.arxiv_2406_00253.Example37Base
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.Jacobson.Semiprimary

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.GlobalDimension
import TauCeti.RingTheory.GlobalDimension.MulOpposite

/-!
# Example 3.7 Global Dimension: `gldim A = n - 1` and Invariant Equality

This module proves `gldimRight.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞)` for
`1 ≤ n` and deduces `Findim Aᵒᵖ = dell A = ddell A = gldim A = gldim Aᵒᵖ = n - 1` via
Proposition 2.3 (`all_invariants_eq_of_gldimRight_lt_top`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti TauCeti.PathAlgebra

universe u

section GlobalDim

variable (K : Type u) [Field K] (n : ℕ)

private lemma op_mul_eq_zero_of_mem_jacobson_37 {a b : (Example37Alg K n)ᵐᵒᵖ}
    (ha : a ∈ Ring.jacobson (Example37Alg K n)ᵐᵒᵖ)
    (hb : b ∈ Ring.jacobson (Example37Alg K n)ᵐᵒᵖ) :
    a * b = 0 := by
  have ha' : a.unop ∈ Ring.jacobson (Example37Alg K n) :=
    (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := a)).mp ha
  have hb' : b.unop ∈ Ring.jacobson (Example37Alg K n) :=
    (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := b)).mp hb
  have hmul : b.unop * a.unop ∈
      Ring.jacobson (Example37Alg K n) * Ring.jacobson (Example37Alg K n) :=
    Ideal.mul_mem_mul hb' ha'
  have hsq : Ring.jacobson (Example37Alg K n) * Ring.jacobson (Example37Alg K n) ≤ ⊥ := by
    have hpow : Ring.jacobson (Example37Alg K n) ^ 2 =
        Ring.jacobson (Example37Alg K n) * Ring.jacobson (Example37Alg K n) := by
      rw [Submodule.pow_succ (Ring.jacobson (Example37Alg K n)),
        Submodule.pow_one (Ring.jacobson (Example37Alg K n))]
    exact hpow.symm ▸ (jacobson_example37Alg_sq_eq_bot K n).le
  exact unop_injective ((Submodule.mem_bot _).mp (hsq hmul))

private lemma syzygy_smul_idem_zero_37
    [IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ]
    (M : Type u) [AddCommGroup M] [Module (Example37Alg K n)ᵐᵒᵖ M]
    (hn : 1 ≤ n) (z : syzygy (Example37Alg K n)ᵐᵒᵖ 1 M) :
    op (example37Idem K n ⟨⟨0, hn⟩⟩) • z = 0 := by
  let v₀ : Example37Vertex n := ⟨⟨0, hn⟩⟩
  let w : syzygy1 (Example37Alg K n)ᵐᵒᵖ (syzygy (Example37Alg K n)ᵐᵒᵖ 0 M) :=
    syzygySuccEquiv (Example37Alg K n)ᵐᵒᵖ 0 M z
  let P := projCoverMod (Example37Alg K n)ᵐᵒᵖ (syzygy (Example37Alg K n)ᵐᵒᵖ 0 M)
  have hjac_le : Module.jacobson (Example37Alg K n)ᵐᵒᵖ P ≤
      Ring.jacobson (Example37Alg K n)ᵐᵒᵖ • (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ P) := by
    have _ := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top (Example37Alg K n)ᵐᵒᵖ P
    have hker := IsSemisimpleModule.jacobson_le_ker (f := Submodule.mkQ
      (Ring.jacobson (Example37Alg K n)ᵐᵒᵖ • (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ P)))
    rwa [Submodule.ker_mkQ] at hker
  have hw_mem : w.1 ∈ Ring.jacobson (Example37Alg K n)ᵐᵒᵖ •
      (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ P) :=
    hjac_le ((isProjectiveCover_projCoverMap (Example37Alg K n)ᵐᵒᵖ
      (syzygy (Example37Alg K n)ᵐᵒᵖ 0 M)).ker_le_jacobson w.2)
  have hw0 : op (example37Idem K n v₀) • w = 0 := by
    apply Subtype.ext
    change op (example37Idem K n v₀) • w.1 = 0
    refine Submodule.smul_induction_on hw_mem
      (fun r hr p _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
    rw [← mul_smul]
    have hmul0 : op (example37Idem K n v₀) * r = 0 := by
      apply unop_injective
      change r.unop * example37Idem K n v₀ = 0
      have hr_unop : r.unop ∈ Ring.jacobson (Example37Alg K n) :=
        (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := r)).mp hr
      have hcoeff0 := (mem_jacobson_example37Alg_iff K n r.unop).mp hr_unop
      conv_lhs => rw [decompose_example37Alg K n r.unop]
      simp only [hcoeff0, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_mul]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : v₀ ≠ e.1 := by
        intro heq
        have hlen := e.2.2.down
        have hv0 := congr_arg (fun v : Example37Vertex n ↦ v.val.val) heq
        change 0 = e.1.val.val at hv0
        omega
      rw [Algebra.smul_mul_assoc, example37ArrowElem_mul_example37Idem_of_ne K n e.2.2 hne,
        smul_zero]
    rw [hmul0, zero_smul]
  apply (syzygySuccEquiv (Example37Alg K n)ᵐᵒᵖ 0 M).injective
  rw [map_smul, map_zero]
  exact hw0

private lemma syzygy_smul_idem_step_37
    [IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ]
    (M : Type u) [AddCommGroup M] [Module (Example37Alg K n)ᵐᵒᵖ M]
    (k : ℕ) (v : Example37Vertex n)
    (hout : ∀ (w : Example37Vertex n) (_ : v ⟶ w)
      (y : syzygy (Example37Alg K n)ᵐᵒᵖ (k + 1) M),
      op (example37Idem K n w) • y = 0)
    (z : syzygy (Example37Alg K n)ᵐᵒᵖ (k + 2) M) :
    op (example37Idem K n v) • z = 0 := by
  let Y := syzygy (Example37Alg K n)ᵐᵒᵖ (k + 1) M
  let P := projCoverMod (Example37Alg K n)ᵐᵒᵖ Y
  let π := projCoverMap (Example37Alg K n)ᵐᵒᵖ Y
  let w : syzygy1 (Example37Alg K n)ᵐᵒᵖ Y := syzygySuccEquiv (Example37Alg K n)ᵐᵒᵖ (k + 1) M z
  have hjac_le : ∀ (X : Type u) [AddCommGroup X] [Module (Example37Alg K n)ᵐᵒᵖ X],
      Module.jacobson (Example37Alg K n)ᵐᵒᵖ X ≤
        Ring.jacobson (Example37Alg K n)ᵐᵒᵖ • (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ X) := by
    intro X _ _
    have _ := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top (Example37Alg K n)ᵐᵒᵖ X
    have hker := IsSemisimpleModule.jacobson_le_ker
      (f := Submodule.mkQ (Ring.jacobson (Example37Alg K n)ᵐᵒᵖ •
        (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ X)))
    rwa [Submodule.ker_mkQ] at hker
  have hw_mem : w.1 ∈ Ring.jacobson (Example37Alg K n)ᵐᵒᵖ •
      (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ P) :=
    hjac_le P ((isProjectiveCover_projCoverMap (Example37Alg K n)ᵐᵒᵖ Y).ker_le_jacobson w.2)
  have hw0 : op (example37Idem K n v) • w = 0 := by
    apply Subtype.ext
    change op (example37Idem K n v) • w.1 = 0
    refine Submodule.smul_induction_on hw_mem
      (fun r hr p _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
    rw [← mul_smul]
    have hr_unop : r.unop ∈ Ring.jacobson (Example37Alg K n) :=
      (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := r)).mp hr
    have hcoeff0 := (mem_jacobson_example37Alg_iff K n r.unop).mp hr_unop
    have hmul_r : op (example37Idem K n v) * r =
        op (∑ e : Σ u w : Example37Vertex n, u ⟶ w,
          if e.1 = v then
            (example37Basis K n).repr r.unop (Sum.inr e) • example37ArrowElem K n e.2.2
          else 0) := by
      apply unop_injective
      change r.unop * example37Idem K n v = _
      conv_lhs => rw [decompose_example37Alg K n r.unop]
      simp only [hcoeff0, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1 = v
      · subst he
        simp [Algebra.smul_mul_assoc, example37ArrowElem_mul_example37Idem_self]
      · simp [he, Algebra.smul_mul_assoc,
          example37ArrowElem_mul_example37Idem_of_ne K n e.2.2 (Ne.symm he)]
    have heq_sum : op (example37Idem K n v) * r =
        ∑ e : Σ u w : Example37Vertex n, u ⟶ w,
          op (if e.1 = v then
            (example37Basis K n).repr r.unop (Sum.inr e) • example37ArrowElem K n e.2.2
          else 0) :=
      hmul_r.trans (by simp)
    rw [heq_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with he
    · subst he
      have hsmul_op : op (((example37Basis K n).repr r.unop (Sum.inr e)) •
          example37ArrowElem K n e.2.2) =
          op (algebraMap K (Example37Alg K n) ((example37Basis K n).repr r.unop (Sum.inr e))) *
            op (example37ArrowElem K n e.2.2) := by
        rw [Algebra.smul_def, Algebra.commutes, op_mul]
      rw [hsmul_op, mul_smul]
      have hfactor : op (example37ArrowElem K n e.2.2) =
          op (example37ArrowElem K n e.2.2) * op (example37Idem K n e.2.1) := by
        apply unop_injective
        change example37ArrowElem K n e.2.2 =
          example37Idem K n e.2.1 * example37ArrowElem K n e.2.2
        exact (example37Idem_mul_example37ArrowElem_self K n e.2.2).symm
      rw [hfactor, mul_smul]
      have hker_p : op (example37Idem K n e.2.1) • p ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_smul]
        exact hout e.2.1 e.2.2 (π p)
      have hmem_jac : op (example37Idem K n e.2.1) • p ∈
          Ring.jacobson (Example37Alg K n)ᵐᵒᵖ • (⊤ : Submodule (Example37Alg K n)ᵐᵒᵖ P) :=
        hjac_le P ((isProjectiveCover_projCoverMap (Example37Alg K n)ᵐᵒᵖ Y).ker_le_jacobson hker_p)
      have harr_jac : op (example37ArrowElem K n e.2.2) ∈
          Ring.jacobson (Example37Alg K n)ᵐᵒᵖ :=
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mpr
          (example37ArrowElem_mem_jacobson K n e.2.2)
      have hkill : op (example37ArrowElem K n e.2.2) •
          (op (example37Idem K n e.2.1) • p) = 0 := by
        refine Submodule.smul_induction_on hmem_jac
          (fun s hs q _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
        rw [← mul_smul, op_mul_eq_zero_of_mem_jacobson_37 K n harr_jac hs, zero_smul]
      rw [hkill, smul_zero]
    · simp
  apply (syzygySuccEquiv (Example37Alg K n)ᵐᵒᵖ (k + 1) M).injective
  rw [map_smul, map_zero]
  exact hw0

private lemma syzygy_smul_idem_exact_37
    [IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ] (hn : 1 ≤ n) :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module (Example37Alg K n)ᵐᵒᵖ M]
      (v : Example37Vertex n), v.val.val = d →
      ∀ z : syzygy (Example37Alg K n)ᵐᵒᵖ (d + 1) M, op (example37Idem K n v) • z = 0
  | 0, M, _, _, v, hv, z => by
    have hv0 : v = ⟨⟨0, hn⟩⟩ := Example37Vertex.ext (Fin.ext hv)
    subst hv0
    exact syzygy_smul_idem_zero_37 K n M hn z
  | d + 1, M, _, _, v, hv, z => by
    refine syzygy_smul_idem_step_37 K n M d v (fun w hvw y ↦ ?_) z
    have hwd : w.val.val = d := by
      have hlen := hvw.down
      omega
    exact syzygy_smul_idem_exact_37 hn d M w hwd y

private lemma syzygy_smul_idem_all_37
    [IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ] (hn : 1 ≤ n)
    (M : Type u) [AddCommGroup M] [Module (Example37Alg K n)ᵐᵒᵖ M]
    (v : Example37Vertex n) (z : syzygy (Example37Alg K n)ᵐᵒᵖ n M) :
    op (example37Idem K n v) • z = 0 := by
  let d := v.val.val
  have hlt : d + 1 ≤ n := v.val.isLt
  have hadd : n = (d + 1) + (n - (d + 1)) := by omega
  let e1 := syzygyEquivOfEq (Example37Alg K n)ᵐᵒᵖ hadd M
  obtain ⟨e2⟩ := syzygy_add_nonempty_linearEquiv (Example37Alg K n)ᵐᵒᵖ (d + 1) (n - (d + 1)) M
  let e := e1.trans e2
  apply e.injective
  rw [map_smul, map_zero]
  exact syzygy_smul_idem_exact_37 K n hn d (syzygy (Example37Alg K n)ᵐᵒᵖ (n - (d + 1)) M) v rfl
    (e z)

private lemma hasProjectiveDimensionLE_of_syzygy_subsingleton_37
    {S : Type u} [Ring S] [IsSemiprimaryRing S] :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module S M],
      Subsingleton (syzygy S (d + 1) M) →
      HasProjectiveDimensionLE (ModuleCat.of S M) d
  | 0, M, _, _, hsub => by
    obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S (syzygyZeroEquiv S M)
    have hsub1 : Subsingleton (syzygy1 S M) :=
      ((syzygySuccEquiv S 0 M).trans e1).symm.injective.subsingleton
    have hker : LinearMap.ker (projCoverMap S M) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      exact congr_arg Subtype.val (hsub1.elim ⟨z, hz⟩ 0)
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    have e : projCoverMod S M ≃ₗ[S] M :=
      LinearEquiv.ofBijective (projCoverMap S M)
        ⟨LinearMap.ker_eq_bot.mp hker, (isProjectiveCover_projCoverMap S M).surjective⟩
    have _ : Module.Projective S M := Module.Projective.of_equiv e
    have _ : CategoryTheory.Projective (ModuleCat.of S M) :=
      (IsProjective.iff_projective M).mp inferInstance
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    infer_instance
  | d + 1, M, _, _, hsub => by
    obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv S (d + 1) 1 M
    obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S (syzygyZeroEquiv S M)
    obtain ⟨e⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv S (d + 1)
      ((syzygySuccEquiv S 0 M).trans e1)
    have heq : syzygy S (d + 2) M ≃ₗ[S] syzygy S (d + 1) (syzygy1 S M) :=
      (syzygyEquivOfEq S (by omega : d + 2 = (d + 1) + 1) M).trans (eadd.trans e)
    have hsub1 : Subsingleton (syzygy S (d + 1) (syzygy1 S M)) := heq.symm.injective.subsingleton
    have hker := hasProjectiveDimensionLE_of_syzygy_subsingleton_37 d (syzygy1 S M) hsub1
    exact ((projCoverMap S M).hasProjectiveDimensionLE_succ_iff_ker
      (isProjectiveCover_projCoverMap S M).surjective d).mpr hker

/-- Upper bound `gldim A ≤ n - 1` for `Example37Alg K n` (`1 ≤ n`). -/
lemma example37Alg_gldimRight_le (hn : 1 ≤ n) :
    gldimRight.{u, u} (Example37Alg K n) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  have _ : IsSemiprimaryRing (Example37Alg K n) := isSemiprimaryRing_example37Alg K n
  have _ : IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (Example37Alg K n)).mpr inferInstance
  rw [gldimRight_def, TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u}]
  intro M
  have hsub : Subsingleton (syzygy (Example37Alg K n)ᵐᵒᵖ n (M : Type u)) := by
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    suffices h0 : ∀ z : syzygy (Example37Alg K n)ᵐᵒᵖ n (M : Type u), z = 0 by
      rw [h0 z₁, h0 z₂]
    intro z
    calc z = (1 : (Example37Alg K n)ᵐᵒᵖ) • z := (one_smul _ z).symm
      _ = (∑ v : Example37Vertex n, op (example37Idem K n v)) • z := by
          congr 1
          apply unop_injective
          change (1 : Example37Alg K n) = unop (∑ v : Example37Vertex n, op (example37Idem K n v))
          rw [← sum_example37Idem K n]
          simp
      _ = ∑ v : Example37Vertex n, op (example37Idem K n v) • z := Finset.sum_smul
      _ = 0 := Finset.sum_eq_zero fun v _ ↦ syzygy_smul_idem_all_37 K n hn (M : Type u) v z
  have hsub' : Subsingleton (syzygy (Example37Alg K n)ᵐᵒᵖ ((n - 1) + 1) (M : Type u)) := by
    have heq := syzygyEquivOfEq (Example37Alg K n)ᵐᵒᵖ (by omega : n = (n - 1) + 1) (M : Type u)
    exact heq.symm.injective.subsingleton
  exact hasProjectiveDimensionLE_of_syzygy_subsingleton_37 (n - 1) (M : Type u) hsub'

/-- The 1-dimensional simple right `Example37Alg K n`-module at vertex `v`. -/
@[ext]
structure Example37SimpleRight (K : Type u) (n : ℕ) (v : Example37Vertex n) : Type u where
  /-- Construct from a scalar in `K`. -/
  ofVal ::
  /-- Underlying scalar in `K`. -/
  val : K

omit [Field K] in
@[simp]
lemma Example37SimpleRight.val_ofVal (v : Example37Vertex n) (c : K) :
    (Example37SimpleRight.ofVal c : Example37SimpleRight K n v).val = c :=
  rfl

instance instAddCommGroupExample37SimpleRight (v : Example37Vertex n) :
    AddCommGroup (Example37SimpleRight K n v) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := Example37SimpleRight.ext (add_assoc _ _ _)
  zero_add _ := Example37SimpleRight.ext (zero_add _)
  add_zero _ := Example37SimpleRight.ext (add_zero _)
  nsmul_zero _ := Example37SimpleRight.ext (zero_nsmul _)
  nsmul_succ k x := Example37SimpleRight.ext (succ_nsmul x.val k)
  zsmul_zero' _ := Example37SimpleRight.ext (zero_zsmul _)
  zsmul_succ' k x := Example37SimpleRight.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := Example37SimpleRight.ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel _ := Example37SimpleRight.ext (neg_add_cancel _)
  add_comm _ _ := Example37SimpleRight.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Example37SimpleRight.ext (sub_eq_add_neg _ _)

@[simp]
lemma Example37SimpleRight.val_zero (v : Example37Vertex n) :
    (0 : Example37SimpleRight K n v).val = 0 :=
  rfl

instance instModuleExample37SimpleRight (v : Example37Vertex n) :
    Module (Example37Alg K n)ᵐᵒᵖ (Example37SimpleRight K n v) where
  smul a x := ⟨(example37Basis K n).repr a.unop (Sum.inl v) * x.val⟩
  one_smul x := Example37SimpleRight.ext (by
    let f : Example37Alg K n →ₗ[K] (Example37Vertex n ⊕ Σ u z : Example37Vertex n, u ⟶ z) →₀ K :=
      (example37Basis K n).repr.toLinearMap
    change f 1 (Sum.inl v) * x.val = x.val
    rw [← sum_example37Idem K n, map_sum, finsupp_sum_apply_37, Finset.sum_eq_single v]
    · change (example37Basis K n).repr (example37Idem K n v) (Sum.inl v) * x.val = x.val
      rw [← example37Basis_inl, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul]
    · intro w _ hw
      change (example37Basis K n).repr (example37Idem K n w) (Sum.inl v) = 0
      rw [← example37Basis_inl, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Sum.inl_injective.ne hw.symm)]
    · intro hv; exact absurd (Finset.mem_univ v) hv)
  mul_smul a b x := Example37SimpleRight.ext (by
    change (example37Basis K n).repr (b.unop * a.unop) (Sum.inl v) * x.val =
      (example37Basis K n).repr a.unop (Sum.inl v) *
        ((example37Basis K n).repr b.unop (Sum.inl v) * x.val)
    rw [example37Basis_repr_mul_inl K n v b.unop a.unop]
    ring)
  smul_zero _ := Example37SimpleRight.ext (mul_zero _)
  smul_add _ _ _ := Example37SimpleRight.ext (mul_add _ _ _)
  add_smul a b x := Example37SimpleRight.ext (by
    change (example37Basis K n).repr (a.unop + b.unop) (Sum.inl v) * x.val =
      (example37Basis K n).repr a.unop (Sum.inl v) * x.val +
        (example37Basis K n).repr b.unop (Sum.inl v) * x.val
    rw [map_add, Finsupp.add_apply, add_mul])
  zero_smul x := Example37SimpleRight.ext (by
    change (example37Basis K n).repr (0 : Example37Alg K n) (Sum.inl v) * x.val = 0
    rw [map_zero, Finsupp.zero_apply, zero_mul])

@[simp]
lemma Example37SimpleRight.val_smul (v : Example37Vertex n) (a : (Example37Alg K n)ᵐᵒᵖ)
    (x : Example37SimpleRight K n v) :
    (a • x).val = (example37Basis K n).repr a.unop (Sum.inl v) * x.val :=
  rfl

private def Example37ProjRight (v : Example37Vertex n) :
    Submodule (Example37Alg K n)ᵐᵒᵖ (Example37Alg K n)ᵐᵒᵖ :=
  Submodule.span (Example37Alg K n)ᵐᵒᵖ {op (example37Idem K n v)}

private lemma mem_example37ProjRight_iff (v : Example37Vertex n) (x : (Example37Alg K n)ᵐᵒᵖ) :
    x ∈ Example37ProjRight K n v ↔ example37Idem K n v * x.unop = x.unop := by
  rw [Example37ProjRight, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    change example37Idem K n v * (example37Idem K n v * r.unop) = example37Idem K n v * r.unop
    rw [← mul_assoc, example37Idem_mul_self]
  · intro hx
    refine ⟨x, unop_injective hx⟩

private def example37ProjRetract (v : Example37Vertex n) :
    (Example37Alg K n)ᵐᵒᵖ →ₗ[(Example37Alg K n)ᵐᵒᵖ] Example37ProjRight K n v where
  toFun x := ⟨op (example37Idem K n v * x.unop),
    (mem_example37ProjRight_iff K n v _).mpr (by
      change example37Idem K n v * (example37Idem K n v * x.unop) = example37Idem K n v * x.unop
      rw [← mul_assoc, example37Idem_mul_self])⟩
  map_add' _ _ := Subtype.ext (unop_injective (mul_add _ _ _))
  map_smul' r x := Subtype.ext (unop_injective (by
    change example37Idem K n v * (x.unop * r.unop) = (example37Idem K n v * x.unop) * r.unop
    rw [mul_assoc]))

private instance instModuleProjectiveExample37ProjRight (v : Example37Vertex n) :
    Module.Projective (Example37Alg K n)ᵐᵒᵖ (Example37ProjRight K n v) := by
  refine Module.Projective.of_split
    (Example37ProjRight K n v).subtype (example37ProjRetract K n v) ?_
  ext x : 1
  exact Subtype.ext (unop_injective ((mem_example37ProjRight_iff K n v x.1).mp x.2))

private def example37ProjToSimple (v : Example37Vertex n) :
    Example37ProjRight K n v →ₗ[(Example37Alg K n)ᵐᵒᵖ] Example37SimpleRight K n v where
  toFun p := ⟨(example37Basis K n).repr p.1.unop (Sum.inl v)⟩
  map_add' p q := Example37SimpleRight.ext (by
    change (example37Basis K n).repr (p.1.unop + q.1.unop) (Sum.inl v) =
      (example37Basis K n).repr p.1.unop (Sum.inl v) +
        (example37Basis K n).repr q.1.unop (Sum.inl v)
    rw [map_add, Finsupp.add_apply])
  map_smul' r p := Example37SimpleRight.ext (by
    rw [RingHom.id_apply]
    change (example37Basis K n).repr (p.1.unop * r.unop) (Sum.inl v) =
      (example37Basis K n).repr r.unop (Sum.inl v) *
        (example37Basis K n).repr p.1.unop (Sum.inl v)
    have hmul : (op (p.1.unop * r.unop) • (⟨1⟩ : Example37SimpleRight K n v)) =
        op r.unop • (op p.1.unop • (⟨1⟩ : Example37SimpleRight K n v)) := by
      rw [← mul_smul]; rfl
    have hval := congr_arg Example37SimpleRight.val hmul
    simpa [mul_one] using hval)

private lemma example37ProjToSimple_surjective (v : Example37Vertex n) :
    Function.Surjective (example37ProjToSimple K n v) := by
  intro c
  let p : Example37ProjRight K n v := ⟨op (c.val • example37Idem K n v),
    (mem_example37ProjRight_iff K n v _).mpr (by
      change example37Idem K n v * (c.val • example37Idem K n v) = c.val • example37Idem K n v
      rw [Algebra.mul_smul_comm, example37Idem_mul_self])⟩
  refine ⟨p, Example37SimpleRight.ext ?_⟩
  change (example37Basis K n).repr (c.val • example37Idem K n v) (Sum.inl v) = c.val
  rw [map_smul, Finsupp.smul_apply, ← example37Basis_inl, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma decompose_example37ProjRight (v : Example37Vertex n) (p : Example37ProjRight K n v) :
    p.1.unop = (example37Basis K n).repr p.1.unop (Sum.inl v) • example37Idem K n v +
      ∑ e : Σ u w : Example37Vertex n, u ⟶ w,
        if e.2.1 = v then
          (example37Basis K n).repr p.1.unop (Sum.inr e) • example37ArrowElem K n e.2.2
        else 0 := by
  have hp : example37Idem K n v * p.1.unop = p.1.unop :=
    (mem_example37ProjRight_iff K n v p.1).mp p.2
  conv_lhs => rw [← hp, decompose_example37Alg K n p.1.unop]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single v]
    · rw [Algebra.mul_smul_comm, example37Idem_mul_self]
    · intro w _ hw
      rw [Algebra.mul_smul_comm, example37Idem_mul_of_ne K n hw.symm, smul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e.2.1 = v
    · subst he
      simp only [↓reduceIte]
      rw [Algebra.mul_smul_comm, example37Idem_mul_example37ArrowElem_self]
    · simp only [he, ↓reduceIte]
      rw [Algebra.mul_smul_comm, example37Idem_mul_example37ArrowElem_of_ne K n e.2.2 (Ne.symm he),
        smul_zero]

private def arrow37ElemToSimple (u v : Example37Vertex n) (a : u ⟶ v) :
    Example37SimpleRight K n u →ₗ[(Example37Alg K n)ᵐᵒᵖ] Example37ProjRight K n v where
  toFun c := ⟨op (c.val • example37ArrowElem K n a),
    (mem_example37ProjRight_iff K n v _).mpr (by
      change example37Idem K n v * (c.val • example37ArrowElem K n a) =
        c.val • example37ArrowElem K n a
      rw [Algebra.mul_smul_comm, example37Idem_mul_example37ArrowElem_self])⟩
  map_add' _ _ := Subtype.ext (unop_injective (add_smul _ _ _))
  map_smul' r c := Subtype.ext (unop_injective (by
    rw [RingHom.id_apply]
    change ((example37Basis K n).repr r.unop (Sum.inl u) * c.val) • example37ArrowElem K n a =
      (c.val • example37ArrowElem K n a) * r.unop
    conv_rhs => rw [decompose_example37Alg K n r.unop]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ w : Example37Vertex n,
        (c.val • example37ArrowElem K n a) *
          ((example37Basis K n).repr r.unop (Sum.inl w) • example37Idem K n w) =
        ((example37Basis K n).repr r.unop (Sum.inl u) * c.val) • example37ArrowElem K n a := by
      rw [Finset.sum_eq_single u]
      · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          example37ArrowElem_mul_example37Idem_self, smul_smul, mul_comm]
      · intro w _ hw
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          example37ArrowElem_mul_example37Idem_of_ne K n a hw, smul_zero, smul_zero]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hsum2 : ∑ e : Σ w₁ w₂ : Example37Vertex n, w₁ ⟶ w₂,
        (c.val • example37ArrowElem K n a) *
          ((example37Basis K n).repr r.unop (Sum.inr e) • example37ArrowElem K n e.2.2) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, example37ArrowElem_mul_example37ArrowElem,
        smul_zero, smul_zero]
    rw [hsum1, hsum2, add_zero]))

private lemma arrow37ElemToSimple_injective {u v : Example37Vertex n} (a : u ⟶ v) :
    Function.Injective (arrow37ElemToSimple K n u v a) := by
  intro c₁ c₂ h
  have heq : c₁.val • example37ArrowElem K n a = c₂.val • example37ArrowElem K n a :=
    congr_arg (fun p : Example37ProjRight K n v ↦ p.1.unop) h
  by_contra hne
  have hval_ne : c₁.val ≠ c₂.val := fun hv ↦ hne (Example37SimpleRight.ext hv)
  have hsub : (c₁.val - c₂.val) • example37ArrowElem K n a = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_ne_zero (sub_ne_zero.mpr hval_ne) (example37ArrowElem_ne_zero K n a)) hsub

private def proj37LastEquivSimple (hn : 1 ≤ n) :
    Example37ProjRight K n ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⟩ ≃ₗ[(Example37Alg K n)ᵐᵒᵖ]
      Example37SimpleRight K n ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⟩ := by
  let vLast : Example37Vertex n := ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⟩
  refine LinearEquiv.ofBijective (example37ProjToSimple K n vLast)
    ⟨?_, example37ProjToSimple_surjective K n _⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply unop_injective
  rw [decompose_example37ProjRight K n vLast p]
  have hp0 : (example37Basis K n).repr p.1.unop (Sum.inl vLast) = 0 :=
    congr_arg Example37SimpleRight.val hp
  rw [hp0, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun ⟨u, w, a⟩ _ ↦ ?_
  split_ifs with hw
  · subst hw
    have hlt := u.val.isLt
    have ha := a.down
    change u.val.val = (n - 1) + 1 at ha
    omega
  · rfl

private def kerProj37Equiv (k : ℕ) (hk : k + 1 < n) :
    Example37SimpleRight K n ⟨⟨k + 1, hk⟩⟩ ≃ₗ[(Example37Alg K n)ᵐᵒᵖ]
      LinearMap.ker (example37ProjToSimple K n ⟨⟨k, Nat.lt_of_succ_lt hk⟩⟩) := by
  let vK : Example37Vertex n := ⟨⟨k, Nat.lt_of_succ_lt hk⟩⟩
  let vNext : Example37Vertex n := ⟨⟨k + 1, hk⟩⟩
  let f : Example37SimpleRight K n vNext →ₗ[(Example37Alg K n)ᵐᵒᵖ]
      LinearMap.ker (example37ProjToSimple K n vK) :=
    (arrow37ElemToSimple K n vNext vK (example37Horiz k hk)).codRestrict _ fun c ↦ by
      rw [LinearMap.mem_ker]
      apply Example37SimpleRight.ext
      change (example37Basis K n).repr
        (c.val • example37ArrowElem K n (example37Horiz k hk)) (Sum.inl vK) = 0
      have hne : (Sum.inr ⟨vNext, vK, example37Horiz k hk⟩ :
          Example37Vertex n ⊕ Σ u w : Example37Vertex n, u ⟶ w) ≠ Sum.inl vK := Sum.inr_ne_inl
      rw [map_smul, Finsupp.smul_apply,
        ← example37Basis_inr K n ⟨vNext, vK, example37Horiz k hk⟩,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  refine LinearEquiv.ofBijective f ⟨fun c₁ c₂ h ↦
    arrow37ElemToSimple_injective K n (example37Horiz k hk) (congr_arg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  refine ⟨⟨(example37Basis K n).repr p.1.unop (Sum.inr ⟨vNext, vK, example37Horiz k hk⟩)⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply unop_injective
  have hdec := decompose_example37ProjRight K n vK p
  have hp0 : (example37Basis K n).repr p.1.unop (Sum.inl vK) = 0 :=
    congr_arg Example37SimpleRight.val hp
  rw [hp0, zero_smul, zero_add] at hdec
  change ((example37Basis K n).repr p.1.unop
    (Sum.inr ⟨vNext, vK, example37Horiz k hk⟩)) • example37ArrowElem K n (example37Horiz k hk) =
    p.1.unop
  conv_rhs => rw [hdec]
  rw [Finset.sum_eq_single ⟨vNext, vK, example37Horiz k hk⟩]
  · simp only [↓reduceIte]
  · rintro ⟨u, w, a⟩ _ hne
    split_ifs with hw
    · subst hw
      have ha := a.down
      have hu : u = vNext := Example37Vertex.ext (Fin.ext ha)
      subst hu
      exact absurd rfl hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma projDim_example37SimpleRight (hn : 1 ≤ n) :
    ∀ (r : ℕ) (k : Fin n), (n - 1) - k.val = r →
      projectiveDimension (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ
        (Example37SimpleRight K n ⟨k⟩)) = (r : WithBot ℕ∞)
  | 0, k, hk => by
    change (n - 1) - k.val = 0 at hk
    have hlt : k.val < n := k.isLt
    have hkn : k = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
      apply Fin.ext
      change k.val = n - 1
      omega
    subst hkn
    have hproj : CategoryTheory.Projective
        (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ
          (Example37SimpleRight K n ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⟩)) :=
      (IsProjective.iff_projective _).mp
        (Module.Projective.of_equiv (proj37LastEquivSimple K n hn))
    exact (projectiveDimension_eq_zero_iff _).mpr ⟨hproj, fun hzero ↦ by
      have hsub : Subsingleton (Example37SimpleRight K n
          ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩⟩) :=
        ModuleCat.isZero_iff_subsingleton.mp hzero
      exact zero_ne_one (congr_arg Example37SimpleRight.val (hsub.elim ⟨0⟩ ⟨1⟩))⟩
  | r + 1, ⟨kval, hklt⟩, hk => by
    change (n - 1) - kval = r + 1 at hk
    have hk1 : kval + 1 < n := by omega
    have ih := projDim_example37SimpleRight hn r ⟨kval + 1, hk1⟩ (by simp; omega)
    have hker_iso : ModuleCat.of (Example37Alg K n)ᵐᵒᵖ
        (LinearMap.ker (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩)) ≅
        ModuleCat.of (Example37Alg K n)ᵐᵒᵖ (Example37SimpleRight K n ⟨⟨kval + 1, hk1⟩⟩) :=
      (kerProj37Equiv K n kval hk1).symm.toModuleIso
    have hpd_ker : projectiveDimension (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ
        (LinearMap.ker (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩))) = (r : WithBot ℕ∞) :=
      (projectiveDimension_eq_of_iso hker_iso).trans ih
    have _ : CategoryTheory.Projective
        (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ (Example37ProjRight K n ⟨⟨kval, hklt⟩⟩)) :=
      (IsProjective.iff_projective _).mp inferInstance
    let T : ShortComplex (ModuleCat.{u} (Example37Alg K n)ᵐᵒᵖ) :=
      { X₁ := ModuleCat.of (Example37Alg K n)ᵐᵒᵖ
          (LinearMap.ker (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩))
        X₂ := ModuleCat.of (Example37Alg K n)ᵐᵒᵖ (Example37ProjRight K n ⟨⟨kval, hklt⟩⟩)
        X₃ := ModuleCat.of (Example37Alg K n)ᵐᵒᵖ (Example37SimpleRight K n ⟨⟨kval, hklt⟩⟩)
        f := ModuleCat.ofHom (LinearMap.ker (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩)).subtype
        g := ModuleCat.ofHom (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩)
        zero := by ext x; exact congr_arg Example37SimpleRight.val (LinearMap.mem_ker.mp x.2) }
    have hT : T.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff T).mpr fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr (example37ProjToSimple_surjective K n _) }
    have hle : HasProjectiveDimensionLE
        (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ (Example37SimpleRight K n ⟨⟨kval, hklt⟩⟩))
        (r + 1) := by
      rw [LinearMap.hasProjectiveDimensionLE_succ_iff_ker
        (example37ProjToSimple_surjective K n _) r]
      exact (projectiveDimension_le_iff _ r).mp hpd_ker.le
    refine le_antisymm ((projectiveDimension_le_iff _ (r + 1)).mpr hle) ?_
    by_contra hnot
    push Not at hnot
    have hlt_pd : HasProjectiveDimensionLT
        (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ (Example37SimpleRight K n ⟨⟨kval, hklt⟩⟩))
        (r + 1) :=
      projectiveDimension_lt_iff.mp hnot
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hproj_s : Module.Projective (Example37Alg K n)ᵐᵒᵖ
          (Example37SimpleRight K n ⟨⟨kval, hklt⟩⟩) :=
        (IsProjective.iff_projective (Example37SimpleRight K n ⟨⟨kval, hklt⟩⟩)).mpr
          (projective_iff_hasProjectiveDimensionLT_one.mpr hlt_pd)
      obtain ⟨s, hs⟩ := Module.projective_lifting_property
        (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩) LinearMap.id
        (example37ProjToSimple_surjective K n ⟨⟨kval, hklt⟩⟩)
      let oneS : Example37SimpleRight K n ⟨⟨kval, hklt⟩⟩ := ⟨1⟩
      have hcoeff : (example37Basis K n).repr (s oneS).1.unop
          (Sum.inl ⟨⟨kval, hklt⟩⟩) = 1 :=
        congr_arg Example37SimpleRight.val (LinearMap.congr_fun hs oneS)
      have hact0 : (op (example37ArrowElem K n (example37Horiz kval hk1)) • oneS) = 0 := by
        apply Example37SimpleRight.ext
        have hne : (Sum.inr ⟨⟨⟨kval + 1, hk1⟩⟩, ⟨⟨kval, hklt⟩⟩, example37Horiz kval hk1⟩ :
            Example37Vertex n ⊕ Σ u w : Example37Vertex n, u ⟶ w) ≠
            Sum.inl ⟨⟨kval, hklt⟩⟩ := Sum.inr_ne_inl
        rw [Example37SimpleRight.val_smul, unop_op, Example37SimpleRight.val_zero]
        change (example37Basis K n).repr (example37ArrowElem K n (example37Horiz kval hk1))
          (Sum.inl ⟨⟨kval, hklt⟩⟩) * (1 : K) = 0
        rw [← example37Basis_inr K n
            ⟨⟨⟨kval + 1, hk1⟩⟩, ⟨⟨kval, hklt⟩⟩, example37Horiz kval hk1⟩,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, zero_mul]
      have hs_zero : (s oneS).1.unop * example37ArrowElem K n (example37Horiz kval hk1) = 0 := by
        have hmap := congr_arg (fun p : Example37ProjRight K n ⟨⟨kval, hklt⟩⟩ ↦ p.1.unop)
          (s.map_smul (op (example37ArrowElem K n (example37Horiz kval hk1))) oneS)
        rw [hact0, map_zero] at hmap
        exact hmap.symm
      have hdec := decompose_example37ProjRight K n ⟨⟨kval, hklt⟩⟩ (s oneS)
      rw [hcoeff, one_smul] at hdec
      have hmul : (s oneS).1.unop * example37ArrowElem K n (example37Horiz kval hk1) =
          example37ArrowElem K n (example37Horiz kval hk1) := by
        conv_lhs => rw [hdec]
        rw [add_mul, example37Idem_mul_example37ArrowElem_self, Finset.sum_mul]
        have hsum0 : ∑ e : Σ u w : Example37Vertex n, u ⟶ w,
            (if e.2.1 = ⟨⟨kval, hklt⟩⟩ then
              (example37Basis K n).repr (s oneS).1.unop (Sum.inr e) •
                example37ArrowElem K n e.2.2
            else 0) * example37ArrowElem K n (example37Horiz kval hk1) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          split_ifs with he
          · rw [Algebra.smul_mul_assoc, example37ArrowElem_mul_example37ArrowElem, smul_zero]
          · exact zero_mul _
        rw [hsum0, add_zero]
      exact example37ArrowElem_ne_zero K n (example37Horiz kval hk1) (hmul.symm.trans hs_zero)
    · have hlt_ker : HasProjectiveDimensionLT
          (ModuleCat.of (Example37Alg K n)ᵐᵒᵖ
            (LinearMap.ker (example37ProjToSimple K n ⟨⟨kval, hklt⟩⟩))) r := by
        have _ : HasProjectiveDimensionLT T.X₂ 1 :=
          projective_iff_hasProjectiveDimensionLT_one.mp ‹_›
        have hX₂ : HasProjectiveDimensionLT T.X₂ r :=
          hasProjectiveDimensionLT_of_ge T.X₂ 1 r (by omega)
        exact ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁ hT r hX₂ hlt_pd
      have hcontra := projectiveDimension_lt_iff.mpr hlt_ker
      rw [hpd_ker] at hcontra
      exact lt_irrefl _ hcontra

/-- Exact global dimension `gldim (Example37Alg K n) = n - 1` for `1 ≤ n`. -/
theorem example37Alg_gldimRight_eq (hn : 1 ≤ n) :
    gldimRight.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm (example37Alg_gldimRight_le K n hn) ?_
  have hpd := projDim_example37SimpleRight K n hn (n - 1) ⟨0, hn⟩ (by simp)
  rw [← hpd, gldimRight_def]
  exact ModuleCat.projectiveDimension_le_globalDimension _

/-- For `1 ≤ n`, all homological dimensions and delooping levels of `Example37Alg K n` equal
`n - 1`. -/
theorem example37Alg_invariants_eq (hn : 1 ≤ n) :
    have _ : IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (Example37Alg K n)).mpr
        (isSemiprimaryRing_example37Alg K n)
    FindimLeft.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      dellAlg (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      ddellAlg (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      gldimRight.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      gldimLeft.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  have _ : Module.Finite K (Example37Alg K n) := moduleFinite_example37Alg K n
  have _ : IsSemiprimaryRing (Example37Alg K n) := isSemiprimaryRing_example37Alg K n
  have hartOp : IsArtinian K (Example37Alg K n)ᵐᵒᵖ := isArtinian_of_fg_of_artinian'
  have hArtOp := isArtinian_of_tower K (S := (Example37Alg K n)ᵐᵒᵖ) hartOp
  have _ : IsArtinianRing (Example37Alg K n)ᵐᵒᵖ := ⟨hArtOp.apply⟩
  have _ : IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (Example37Alg K n)).mpr inferInstance
  have hg : gldimRight.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) :=
    example37Alg_gldimRight_eq K n hn
  have hlt : gldimRight.{u, u} (Example37Alg K n) < ⊤ := by
    rw [hg]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (n - 1))
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    all_invariants_eq_of_gldimRight_lt_top K (Example37Alg K n) hlt le_rfl
  have hgL : gldimLeft.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [h1, h2, h3, hg]
  have hgR_op : gldimRight.{u, u} (Example37Alg K n)ᵐᵒᵖ =
      gldimLeft.{u, u} (Example37Alg K n) := by
    rw [gldimRight_def, gldimLeft_def]
    exact (TauCeti.globalDimension_mulOpposite_of_moduleFinite K (Example37Alg K n)ᵐᵒᵖ).trans
      (TauCeti.globalDimension_mulOpposite_of_moduleFinite K (Example37Alg K n))
  have hFindimL : FindimLeft.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [FindimLeft_def]
    exact (FindimRight_eq_gldimRight_of_ne_top (Example37Alg K n)ᵐᵒᵖ
      (by rw [hgR_op, hgL]; exact WithBot.coe_inj.ne.mpr (ENat.natCast_ne_top _))).trans
      (hgR_op.trans hgL)
  have hdell : dellAlg (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [dellAlg_eq_kdellAlg_one, ← h4, hg]
  have hddell : ddellAlg (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [← h5, ← h4, hg]
  exact ⟨hFindimL, hdell, hddell, hg, hgL⟩

end GlobalDim

end Papers.arxiv_2406_00253
