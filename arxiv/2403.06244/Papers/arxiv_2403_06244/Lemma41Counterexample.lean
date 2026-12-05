module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenbang Zuo, Gongxiang Liu, "Quotient
   Category of a Multiring Category", arXiv:2403.06244, https://arxiv.org/abs/2403.06244, DOI:
   https://doi.org/10.1080/00927872.2025.2595312. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Papers.arxiv_2403_06244.Preliminaries

/-!
# Counterexamples to the Literal Statement of Lemma 4.1

This module proves counterexamples (under standard Lean axioms) to the literal statement of
Lemma 4.1 (`main.tex:489-491`) in Zhenbang Zuo and Gongxiang Liu, *Quotient Category of a
Multiring Category* (`arXiv:2403.06244`), which omits the exactness hypothesis on the tensor
product used in its own proof (`main.tex:527`) and stated explicitly in Lemmas 4.2–4.3 and
Propositions 4.4–4.8.

## Main declarations

* `Papers.arxiv_2403_06244.lemma_4_1_ker_counterexample`: In `ModuleCat.{u} (DualNumber k)`
  over any field `k`, `IsZero` is a two-sided Serre tensor-ideal, yet there exist morphisms
  `f : M ⟶ N` and `g : X ⟶ Y` with `IsZero (kernel f)` and `IsZero (kernel g)` such that
  `¬ IsZero (kernel (f ⊗ₘ g))`.
* `Papers.arxiv_2403_06244.lemma_4_1_coker_counterexample`: Dualizing to
  `(ModuleCat.{u} (DualNumber k))ᵒᵖ` yields morphisms `f, g` with `IsZero (cokernel f)` and
  `IsZero (cokernel g)` yet `¬ IsZero (cokernel (f ⊗ₘ g))`.
-/

public section

universe u

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty ZeroObject

/-- **Lemma 4.1 counterexample (kernel part)**: Over any field `k`, `ModuleCat.{u} (DualNumber k)`
is an abelian monoidal category in which `IsZero` is a two-sided Serre tensor-ideal, yet there
exist morphisms `f : M ⟶ N` and `g : X ⟶ Y` with `IsZero (kernel f)` and `IsZero (kernel g)` such
that `¬ IsZero (kernel (f ⊗ₘ g))`. This shows that the literal statement of Lemma 4.1 requires a
left-exactness (or biexactness) hypothesis on the tensor product. -/
theorem lemma_4_1_ker_counterexample (k : Type u) [Field k] :
    IsTwoSidedSerreTensorIdeal (IsZero (C := ModuleCat.{u} (DualNumber k))) ∧
    ∃ (M N X Y : ModuleCat.{u} (DualNumber k)) (f : M ⟶ N) (g : X ⟶ Y),
      IsZero (kernel f) ∧ IsZero (kernel g) ∧ ¬ IsZero (kernel (f ⊗ₘ g)) := by
  refine ⟨inferInstance, ?_⟩
  let R := DualNumber k
  let fstRingHom : R →+* k := TrivSqZeroExt.fstHom k k k
  let : Module R k := Module.compHom k fstRingHom
  let K : ModuleCat.{u} R := ModuleCat.of R k
  let N : ModuleCat.{u} R := ModuleCat.of R R
  have hsmul : ∀ (r : R) (x : k), r • x = r.fst * x := fun _ _ ↦ rfl
  let fLin : k →ₗ[R] R :=
    { toFun := fun x ↦ TrivSqZeroExt.inr x
      map_add' := fun x y ↦ (TrivSqZeroExt.inrHom k k).map_add x y
      map_smul' := fun r x ↦ by
        change TrivSqZeroExt.inr (r.fst * x) = r * TrivSqZeroExt.inr x
        apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_mul]
          simp
        · rw [TrivSqZeroExt.snd_mul]
          simp }
  let f : K ⟶ N := ModuleCat.ofHom fLin
  let g : K ⟶ K := 𝟙 K
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h := congrArg TrivSqZeroExt.snd hxy
    simpa [f, fLin] using h
  have hf_mono : Mono f := (ModuleCat.mono_iff_injective f).mpr hf_inj
  have hker_f : IsZero (kernel f) := isZero_kernel_of_mono f
  have hker_g : IsZero (kernel g) := isZero_kernel_of_mono g
  have hfg_zero : f ⊗ₘ g = 0 := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    change (f ⊗ₘ g) (x ⊗ₜ[R] y) = (0 : K ⊗ K ⟶ N ⊗ K) (x ⊗ₜ[R] y)
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    have hfx : f x = (DualNumber.eps : R) • (TrivSqZeroExt.inl x : R) := by
      change TrivSqZeroExt.inr x = (DualNumber.eps : R) * (TrivSqZeroExt.inl x : R)
      apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.fst_mul, DualNumber.fst_eps]
      · simp [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]
    have hgy : g y = y := rfl
    have hepsy : (DualNumber.eps : R) • y = 0 := by
      rw [hsmul, DualNumber.fst_eps, zero_mul]
    rw [hfx, hgy]
    have hmove :
        ((DualNumber.eps : R) • (TrivSqZeroExt.inl x : N)) ⊗ₜ[R] y =
          (TrivSqZeroExt.inl x : N) ⊗ₜ[R] ((DualNumber.eps : R) • y) := by
      have h1 := TensorProduct.smul_tmul_smul (R := R) (DualNumber.eps : R) (1 : R)
        (TrivSqZeroExt.inl x : N) y
      have h2 := TensorProduct.smul_tmul_smul (R := R) (1 : R) (DualNumber.eps : R)
        (TrivSqZeroExt.inl x : N) y
      simp only [one_smul, mul_one, one_mul] at h1 h2
      exact h1.trans h2.symm
    change ((DualNumber.eps : R) • (TrivSqZeroExt.inl x : N)) ⊗ₜ[R] y = 0
    rw [hmove, hepsy, TensorProduct.tmul_zero]
  have hKK_nz : ¬ IsZero (K ⊗ K) := by
    intro hz
    let mulBilin : k →ₗ[R] k →ₗ[R] k :=
      { toFun := fun x ↦
          { toFun := fun y ↦ x * y
            map_add' := fun y₁ y₂ ↦ mul_add x y₁ y₂
            map_smul' := fun r y ↦ by
              simp only [RingHom.id_apply]
              rw [hsmul, hsmul]
              ring }
        map_add' := fun x₁ x₂ ↦ by
          ext y
          exact add_mul x₁ x₂ y
        map_smul' := fun r x ↦ by
          ext y
          simp only [RingHom.id_apply]
          change (r.fst * x) * y = r.fst * (x * y)
          ring }
    let mulMap : (K ⊗ K : ModuleCat.{u} R) →ₗ[R] K := TensorProduct.lift mulBilin
    have hid0 : (𝟙 (K ⊗ K) : K ⊗ K ⟶ K ⊗ K) = 0 := (IsZero.iff_id_eq_zero _).mp hz
    have htmul0 : ((1 : k) ⊗ₜ[R] (1 : k) : (K ⊗ K : ModuleCat.{u} R)) = 0 := by
      have h := congrArg (fun φ : K ⊗ K ⟶ K ⊗ K ↦ φ ((1 : k) ⊗ₜ[R] (1 : k))) hid0
      simpa using h
    have h10 : (1 : k) = 0 := by
      have h := congrArg mulMap htmul0
      have h' : mulMap ((1 : k) ⊗ₜ[R] (1 : k)) = 1 := by
        change TensorProduct.lift mulBilin ((1 : k) ⊗ₜ[R] (1 : k)) = 1
        rw [TensorProduct.lift.tmul]
        simp [mulBilin]
      rw [h', map_zero] at h
      exact h
    exact one_ne_zero h10
  have hker_iso : kernel (f ⊗ₘ g) ≅ K ⊗ K := by
    rw [hfg_zero]
    exact kernelZeroIsoSource
  exact ⟨K, N, K, K, f, g, hker_f, hker_g, fun hzk ↦ hKK_nz (hzk.of_iso hker_iso.symm)⟩

/-- **Lemma 4.1 counterexample (cokernel part)**: Dualizing `lemma_4_1_ker_counterexample` to
`(ModuleCat.{u} (DualNumber k))ᵒᵖ` yields an abelian monoidal category in which `IsZero` is a
two-sided Serre tensor-ideal, together with morphisms `f, g` satisfying `IsZero (cokernel f)` and
`IsZero (cokernel g)` yet `¬ IsZero (cokernel (f ⊗ₘ g))`. -/
theorem lemma_4_1_coker_counterexample (k : Type u) [Field k] :
    IsTwoSidedSerreTensorIdeal (IsZero (C := (ModuleCat.{u} (DualNumber k))ᵒᵖ)) ∧
    ∃ (M N X Y : (ModuleCat.{u} (DualNumber k))ᵒᵖ) (f : M ⟶ N) (g : X ⟶ Y),
      IsZero (cokernel f) ∧ IsZero (cokernel g) ∧ ¬ IsZero (cokernel (f ⊗ₘ g)) := by
  have hserre : IsTwoSidedSerreTensorIdeal (IsZero (C := (ModuleCat.{u} (DualNumber k))ᵒᵖ)) := by
    have : IsTwoSidedTensorIdeal (IsZero (C := (ModuleCat.{u} (DualNumber k))ᵒᵖ)) :=
      { tensor_left := fun X Y hY ↦ by
          rw [IsZero.iff_id_eq_zero] at hY ⊢
          have hY' : IsZero Y.unop := by
            rw [IsZero.iff_id_eq_zero]
            exact Quiver.Hom.op_inj (by simpa using hY)
          have hXY : IsZero (X.unop ⊗ Y.unop) :=
            IsTwoSidedTensorIdeal.tensor_left X.unop hY'
          have hid : (𝟙 (X.unop ⊗ Y.unop)) = 0 := (IsZero.iff_id_eq_zero _).mp hXY
          exact congrArg Quiver.Hom.op hid
        tensor_right := fun {X} Y hX ↦ by
          rw [IsZero.iff_id_eq_zero] at hX ⊢
          have hX' : IsZero X.unop := by
            rw [IsZero.iff_id_eq_zero]
            exact Quiver.Hom.op_inj (by simpa using hX)
          have hXY : IsZero (X.unop ⊗ Y.unop) :=
            IsTwoSidedTensorIdeal.tensor_right Y.unop hX'
          have hid : (𝟙 (X.unop ⊗ Y.unop)) = 0 := (IsZero.iff_id_eq_zero _).mp hXY
          exact congrArg Quiver.Hom.op hid }
    exact {}
  obtain ⟨_, M, N, X, Y, f, g, hkf, hkg, hkfg⟩ := lemma_4_1_ker_counterexample k
  refine ⟨hserre, Opposite.op N, Opposite.op M, Opposite.op Y, Opposite.op X, f.op, g.op,
    ?_, ?_, ?_⟩
  · exact (IsZero.op hkf).of_iso (cokernelOpOp f)
  · exact (IsZero.op hkg).of_iso (cokernelOpOp g)
  · intro hzc
    rw [op_tensor_op] at hzc
    have hzop : IsZero (Opposite.op (kernel (f ⊗ₘ g))) := hzc.of_iso (cokernelOpOp (f ⊗ₘ g)).symm
    exact hkfg (IsZero.of_iso (IsZero.unop hzop) (Iso.refl _))

end Papers.arxiv_2403_06244
