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

public import Papers.arxiv_2406_00253.TriangularSyzygy

import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Peirce Components and `k`-Delooping Level of Triangular Extensions (Lemma 3.2)

This module formalizes the functorial properties of the Peirce components `X e₁` and `X e₂`, the
embedding `M ↦ (M, 0, 0)`, and Lemma 3.2 (`lem:dell A vs dell lambda`) of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`).

## Main results

* `modE1Map`, `modE1Equiv`, `modE1ZeroRightModEquiv`, `modE1TriangularModEquiv`, `modE1_finite`,
  `modE2_finite`, `modE1_isDirectSummand`, `modE1_isStableDirectSummand`: exactness and
  direct-summand properties of the Peirce functor `X ↦ X e₁`.
* `zeroRightMod_isDirectSummand`, `zeroRightModProdEquiv`, `isSimpleModule_zeroRightMod`:
  direct-summand preservation, product distributivity, and simplicity of `(M, 0, 0)`.
* `kdellMod_le_kdellMod_triangularMod`, `kdellMod_triangularMod_le_add_one`,
  `simple_triangularExtAlg_dichotomy`, `kdellAlg_le_kdellAlg_triangularExtAlg`,
  `kdellAlg_triangularExtAlg_le_add_one`: Lemma 3.2 (`lem:dell A vs dell lambda`), showing
  `k-dell_A M ≤ k-dell_Λ (M, N, f) ≤ k-dell_A M + 1` and `k-dell A ≤ k-dell Λ ≤ k-dell A + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory MulOpposite

universe u v w t

/-! ### 1. Functoriality of Peirce Components and Embedding `(M, 0, 0)` -/

private lemma isStableDirectSummand_prodMap {S : Type u} [Ring S]
    {M₁ : Type v} {N₁ : Type w} {M₂ : Type*} {N₂ : Type*}
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup N₁] [Module S N₁]
    [AddCommGroup M₂] [Module S M₂] [AddCommGroup N₂] [Module S N₂]
    (h1 : IsStableDirectSummand S M₁ N₁) (h2 : IsStableDirectSummand S M₂ N₂) :
    IsStableDirectSummand S (M₁ × M₂) (N₁ × N₂) := by
  rcases h1 with ⟨P₁, _, _, hP₁_fin, hP₁_proj, hd1⟩
  rcases h2 with ⟨P₂, _, _, hP₂_fin, hP₂_proj, hd2⟩
  let e : ((N₁ × P₁) × (N₂ × P₂)) ≃ₗ[S] ((N₁ × N₂) × (P₁ × P₂)) :=
    { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact ⟨P₁ × P₂, inferInstance, inferInstance,
    @Module.Finite.prod S P₁ P₂ _ _ _ _ _ hP₁_fin hP₂_fin, inferInstance,
    (hd1.prodMap hd2).of_linearEquiv_right e⟩

/-- Action of a `(TriangularExtAlg A)ᵐᵒᵖ`-linear map on the first Peirce component `X e₁`. -/
def modE1Map {A : Type u} [Ring A] {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [AddCommGroup Y] [Module (TriangularExtAlg A)ᵐᵒᵖ Y]
    (g : X →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] Y) :
    modE1 A X →ₗ[Aᵐᵒᵖ] modE1 A Y where
  toFun x := ⟨g x.1, by
    rcases x.2 with ⟨x₀, hx₀⟩
    exact ⟨g x₀, by rw [hx₀, g.map_smul]⟩⟩
  map_add' x₁ x₂ := by apply Subtype.ext; exact g.map_add x₁.1 x₂.1
  map_smul' a x := by
    rw [RingHom.id_apply]
    apply Subtype.ext
    change g (op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • x.1) =
      op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • g x.1
    exact g.map_smul (op ⟨unop a, 0, 0⟩) x.1

/-- `Aᵐᵒᵖ`-linear equivalence `X e₁ ≃ₗ[Aᵐᵒᵖ] Y e₁` induced by `e : X ≃ₗ[Λᵐᵒᵖ] Y`. -/
def modE1Equiv {A : Type u} [Ring A] {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [AddCommGroup Y] [Module (TriangularExtAlg A)ᵐᵒᵖ Y]
    (e : X ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] Y) :
    modE1 A X ≃ₗ[Aᵐᵒᵖ] modE1 A Y where
  toFun := modE1Map e.toLinearMap
  invFun := modE1Map e.symm.toLinearMap
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := (modE1Map e.toLinearMap).map_add x₁ x₂
  map_smul' a x := (modE1Map e.toLinearMap).map_smul a x

/-- `Aᵐᵒᵖ`-linear equivalence `(zeroRightMod A M) e₁ ≃ₗ[Aᵐᵒᵖ] M`. -/
def modE1ZeroRightModEquiv (A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    modE1 A (zeroRightMod A M) ≃ₗ[Aᵐᵒᵖ] M where
  toFun x := x.1.fst
  invFun m := ⟨⟨m, PUnit.unit⟩, ⟨⟨m, PUnit.unit⟩, by
    apply TriangularMod.ext
    · change m = op (1 : A) • m; rw [op_one, one_smul]
    · rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply TriangularMod.ext <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    rw [RingHom.id_apply]
    change (op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • x.1).fst = a • x.1.fst
    rfl

/-- `Aᵐᵒᵖ`-linear equivalence `(TriangularMod A M N f) e₁ ≃ₗ[Aᵐᵒᵖ] M`. -/
def modE1TriangularModEquiv (A : Type u) [Ring A] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    modE1 A (TriangularMod A M N f) ≃ₗ[Aᵐᵒᵖ] M where
  toFun x := x.1.fst
  invFun m := ⟨⟨m, 0⟩, ⟨⟨m, 0⟩, by
    apply TriangularMod.ext
    · change m = op (1 : A) • m; rw [op_one, one_smul]
    · change (0 : N) = f ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A M m) +
        op (0 : TrivExtTopAlg A) • (0 : N)
      rw [op_zero, zero_smul, map_zero, op_zero, zero_smul, add_zero]⟩⟩
  left_inv := fun ⟨⟨m, n⟩, ⟨⟨m₀, n₀⟩, h⟩⟩ ↦ by
    apply Subtype.ext
    have hn : n = 0 := by
      have h2 := congr_arg TriangularMod.snd h
      change n = f ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A M m₀) +
        op (0 : TrivExtTopAlg A) • n₀ at h2
      rw [op_zero, zero_smul, map_zero, op_zero, zero_smul, add_zero] at h2
      exact h2
    apply TriangularMod.ext
    · rfl
    · exact hn.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    rw [RingHom.id_apply]
    change (op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • x.1).fst = a • x.1.fst
    rfl

/-- `Aᵐᵒᵖ`-linear equivalence `modE1 A (X × Y) ≃ₗ[Aᵐᵒᵖ] modE1 A X × modE1 A Y`. -/
def modE1ProdEquiv (A : Type u) [Ring A] (X : Type v) (Y : Type w)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [AddCommGroup Y] [Module (TriangularExtAlg A)ᵐᵒᵖ Y] :
    modE1 A (X × Y) ≃ₗ[Aᵐᵒᵖ] modE1 A X × modE1 A Y where
  toFun p := (⟨p.1.1, by rcases p.2 with ⟨z, hz⟩; exact ⟨z.1, congr_arg Prod.fst hz⟩⟩,
    ⟨p.1.2, by rcases p.2 with ⟨z, hz⟩; exact ⟨z.2, congr_arg Prod.snd hz⟩⟩)
  invFun q := ⟨(q.1.1, q.2.1), by
    rcases q.1.2 with ⟨x, hx⟩
    rcases q.2.2 with ⟨y, hy⟩
    exact ⟨(x, y), Prod.ext hx hy⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma offDiag_mul_b (A : Type u) [Ring A] (m : TopAlg A) :
    (⟨0, 1, 0⟩ : TriangularExtAlg A) * ⟨0, 0, TrivExtTopAlg.inl m⟩ = ⟨0, m, 0⟩ := by
  apply FormalTriangular.ext
  · exact zero_mul 0
  · change (0 : A) • (0 : TopAlg A) +
      op (TrivExtTopAlg.inl m : TrivExtTopAlg A) • (1 : TopAlg A) = m
    rw [zero_smul, zero_add, smul_trivExtTopAlg_right, unop_op, TrivExtTopAlg.inl_fst, one_mul]
  · exact zero_mul (TrivExtTopAlg.inl m)

/-- `Aᵐᵒᵖ`-linear equivalence `modE1 A (ι →₀ (TriangularExtAlg A)ᵐᵒᵖ) ≃ₗ[Aᵐᵒᵖ] (ι →₀ Aᵐᵒᵖ)`. -/
noncomputable def modE1FinsuppEquiv (A : Type u) [Ring A] (ι : Type v) :
    modE1 A (ι →₀ (TriangularExtAlg A)ᵐᵒᵖ) ≃ₗ[Aᵐᵒᵖ] (ι →₀ Aᵐᵒᵖ) :=
  have hz : op (⟨unop (0 : Aᵐᵒᵖ), 0, 0⟩ : TriangularExtAlg A) = 0 := by
    apply unop_injective
    apply FormalTriangular.ext <;> simp
  let toE1 : (ι →₀ Aᵐᵒᵖ) → (ι →₀ (TriangularExtAlg A)ᵐᵒᵖ) :=
    Finsupp.mapRange (fun a ↦ op (⟨unop a, 0, 0⟩ : TriangularExtAlg A)) hz
  let fromE1 : (ι →₀ (TriangularExtAlg A)ᵐᵒᵖ) → (ι →₀ Aᵐᵒᵖ) :=
    Finsupp.mapRange (fun r ↦ op (unop r).fst) rfl
  { toFun := fun x ↦ fromE1 x.1
    invFun := fun g ↦ ⟨toE1 g, ⟨toE1 g, by
      ext i
      simp only [toE1, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      rw [← op_mul, FormalTriangular.mk_idemLeft, FormalTriangular.mul_idemLeft]⟩⟩
    left_inv := fun ⟨v, y, hy⟩ ↦ by
      apply Subtype.ext
      ext i
      have hyi : v i = op (⟨1, 0, 0⟩ : TriangularExtAlg A) * y i :=
        congr_fun (congr_arg DFunLike.coe hy) i
      simp only [fromE1, toE1, Finsupp.mapRange_apply]
      rw [hyi, ← op_unop (y i), ← op_mul, FormalTriangular.mk_idemLeft,
        FormalTriangular.mul_idemLeft]
      rfl
    right_inv := fun g ↦ by
      ext i
      simp only [fromE1, toE1, Finsupp.mapRange_apply]
      rfl
    map_add' := fun x₁ x₂ ↦ by
      ext i
      simp only [fromE1, AddSubgroup.coe_add, Finsupp.add_apply, Finsupp.mapRange_apply]
      rfl
    map_smul' := fun a x ↦ by
      rw [RingHom.id_apply]
      ext i
      simp only [fromE1, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      change op (unop (op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) * x.1 i)).fst =
        a * op (unop (x.1 i)).fst
      apply unop_injective
      change (unop (x.1 i)).fst * unop a = (unop (x.1 i)).fst * unop a
      rfl }

/-- If `E` is projective over `(TriangularExtAlg A)ᵐᵒᵖ`, then `E e₁` is projective over `Aᵐᵒᵖ`. -/
theorem modE1_projective (A : Type u) [Ring A] (E : Type v)
    [AddCommGroup E] [Module (TriangularExtAlg A)ᵐᵒᵖ E]
    [hE : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ E] :
    Module.Projective Aᵐᵒᵖ (modE1 A E) := by
  rw [Module.projective_def] at hE
  rcases hE with ⟨f, hf⟩
  have _ : Module.Projective Aᵐᵒᵖ (E →₀ Aᵐᵒᵖ) := inferInstance
  have _ : Module.Projective Aᵐᵒᵖ (modE1 A (E →₀ (TriangularExtAlg A)ᵐᵒᵖ)) :=
    Module.Projective.of_equiv (modE1FinsuppEquiv A E).symm
  exact Module.Projective.of_split
    (modE1Map f) (modE1Map (Finsupp.linearCombination (TriangularExtAlg A)ᵐᵒᵖ id))
    (LinearMap.ext fun x ↦ Subtype.ext (hf x.1))

/-- If `X` is finitely generated over `(TriangularExtAlg A)ᵐᵒᵖ`, then `X e₁` is finitely generated
over `Aᵐᵒᵖ`. -/
theorem modE1_finite (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [Module.Finite (TriangularExtAlg A)ᵐᵒᵖ X] :
    Module.Finite Aᵐᵒᵖ (modE1 A X) := by
  classical
  rcases ‹Module.Finite (TriangularExtAlg A)ᵐᵒᵖ X› with ⟨s, hs⟩
  refine ⟨⟨s.image (fun x ↦ ⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • x, ⟨x, rfl⟩⟩), ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨_, x, rfl⟩ -
  have hx : x ∈ Submodule.span (TriangularExtAlg A)ᵐᵒᵖ (s : Set X) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
  | zero =>
    have hz : (⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • (0 : X), ⟨0, rfl⟩⟩ : modE1 A X) = 0 := by
      apply Subtype.ext
      exact smul_zero _
    rw [hz]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    have hadd : (⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • (u + v), ⟨u + v, rfl⟩⟩ : modE1 A X) =
        ⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • u, ⟨u, rfl⟩⟩ +
        ⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • v, ⟨v, rfl⟩⟩ := by
      apply Subtype.ext
      exact smul_add _ _ _
    rw [hadd]
    exact Submodule.add_mem _ hu hv
  | smul r u _ hu =>
    have hsm : (⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • (r • u), ⟨r • u, rfl⟩⟩ : modE1 A X) =
        (op (unop r).fst : Aᵐᵒᵖ) • ⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • u, ⟨u, rfl⟩⟩ := by
      apply Subtype.ext
      change op (⟨1, 0, 0⟩ : TriangularExtAlg A) • (r • u) =
        op (⟨(unop r).fst, 0, 0⟩ : TriangularExtAlg A) •
          (op (⟨1, 0, 0⟩ : TriangularExtAlg A) • u)
      rw [← mul_smul, ← mul_smul, ← op_unop r, ← op_mul, ← op_mul,
        FormalTriangular.mk_idemLeft, FormalTriangular.mul_idemLeft,
        FormalTriangular.idemLeft_mul]
      rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ hu

/-- If `X` is finitely generated over `(TriangularExtAlg A)ᵐᵒᵖ`, then `X e₂` is finitely generated
over `(TrivExtTopAlg A)ᵐᵒᵖ`. -/
theorem modE2_finite (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [Module.Finite (TriangularExtAlg A)ᵐᵒᵖ X] :
    Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A X) := by
  classical
  rcases ‹Module.Finite (TriangularExtAlg A)ᵐᵒᵖ X› with ⟨s, hs⟩
  let g₁ : X → modE2 A X := fun x ↦ ⟨op (⟨0, 0, 1⟩ : TriangularExtAlg A) • x, ⟨x, rfl⟩⟩
  let g₂ : X → modE2 A X := fun x ↦ ⟨op (⟨0, 1, 0⟩ : TriangularExtAlg A) • x,
    ⟨op (⟨0, 1, 0⟩ : TriangularExtAlg A) • x, by
      rw [← mul_smul, ← op_mul, FormalTriangular.mk_idemRight,
        FormalTriangular.mul_idemRight]⟩⟩
  let G := Submodule.span (TrivExtTopAlg A)ᵐᵒᵖ (↑(s.image g₁ ∪ s.image g₂) : Set (modE2 A X))
  have hall : ∀ u : X, u ∈ Submodule.span (TriangularExtAlg A)ᵐᵒᵖ (s : Set X) →
      g₁ u ∈ G ∧ g₂ u ∈ G := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      exact ⟨Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))),
        Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)))⟩
    | zero =>
      have hz1 : g₁ 0 = 0 := by apply Subtype.ext; exact smul_zero _
      have hz2 : g₂ 0 = 0 := by apply Subtype.ext; exact smul_zero _
      exact ⟨hz1 ▸ G.zero_mem, hz2 ▸ G.zero_mem⟩
    | add w₁ w₂ _ _ hw₁ hw₂ =>
      have ha1 : g₁ (w₁ + w₂) = g₁ w₁ + g₁ w₂ := by apply Subtype.ext; exact smul_add _ _ _
      have ha2 : g₂ (w₁ + w₂) = g₂ w₁ + g₂ w₂ := by apply Subtype.ext; exact smul_add _ _ _
      exact ⟨ha1 ▸ G.add_mem hw₁.1 hw₂.1, ha2 ▸ G.add_mem hw₁.2 hw₂.2⟩
    | smul r w _ hw =>
      have hsm2 : g₂ (r • w) =
          (op (TrivExtTopAlg.inl ((unop r).fst • (1 : TopAlg A))) : (TrivExtTopAlg A)ᵐᵒᵖ) •
            g₂ w := by
        apply Subtype.ext
        change op (⟨0, 1, 0⟩ : TriangularExtAlg A) • (r • w) =
          op (⟨0, 0, TrivExtTopAlg.inl ((unop r).fst • (1 : TopAlg A))⟩ : TriangularExtAlg A) •
            (op (⟨0, 1, 0⟩ : TriangularExtAlg A) • w)
        rw [← mul_smul, ← mul_smul, ← op_unop r, ← op_mul, ← op_mul, offDiag_mul_b]
        congr 2
        apply FormalTriangular.ext
        · exact mul_zero (unop r).fst
        · rw [show (unop r * (⟨0, 1, 0⟩ : TriangularExtAlg A)).offDiag =
            (unop r).fst • (1 : TopAlg A) + op (0 : TrivExtTopAlg A) • (unop r).offDiag from rfl,
            op_zero, zero_smul, add_zero]
          rfl
        · exact mul_zero (unop r).snd
      have hsm1 : g₁ (r • w) =
          (op (unop r).snd : (TrivExtTopAlg A)ᵐᵒᵖ) • g₁ w +
          (op (TrivExtTopAlg.inl (unop r).offDiag) : (TrivExtTopAlg A)ᵐᵒᵖ) • g₂ w := by
        apply Subtype.ext
        change op (⟨0, 0, 1⟩ : TriangularExtAlg A) • (r • w) =
          op (⟨0, 0, (unop r).snd⟩ : TriangularExtAlg A) •
            (op (⟨0, 0, 1⟩ : TriangularExtAlg A) • w) +
          op (⟨0, 0, TrivExtTopAlg.inl (unop r).offDiag⟩ : TriangularExtAlg A) •
            (op (⟨0, 1, 0⟩ : TriangularExtAlg A) • w)
        rw [← mul_smul, ← mul_smul, ← mul_smul, ← add_smul, ← op_unop r,
          ← op_mul, ← op_mul, ← op_mul, ← MulOpposite.op_add,
          FormalTriangular.mk_idemRight, FormalTriangular.mul_idemRight,
          FormalTriangular.idemRight_mul, offDiag_mul_b]
        congr 2
        apply FormalTriangular.ext
        · exact (zero_add 0).symm
        · exact (zero_add (unop r).offDiag).symm
        · exact (add_zero (unop r).snd).symm
      exact ⟨hsm1 ▸ G.add_mem (G.smul_mem _ hw.1) (G.smul_mem _ hw.2),
        hsm2 ▸ G.smul_mem _ hw.2⟩
  refine ⟨⟨s.image g₁ ∪ s.image g₂, eq_top_iff.mpr ?_⟩⟩
  rintro ⟨_, x, rfl⟩ -
  have hx : x ∈ Submodule.span (TriangularExtAlg A)ᵐᵒᵖ (s : Set X) := by rw [hs]; trivial
  exact (hall x hx).1

/-- `modE1` preserves direct summands. -/
theorem modE1_isDirectSummand (A : Type u) [Ring A] {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [AddCommGroup Y] [Module (TriangularExtAlg A)ᵐᵒᵖ Y]
    (h : IsDirectSummand (TriangularExtAlg A)ᵐᵒᵖ X Y) :
    IsDirectSummand Aᵐᵒᵖ (modE1 A X) (modE1 A Y) := by
  rcases h with ⟨s, r, hsr⟩
  exact ⟨modE1Map s, modE1Map r,
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hsr x.1)⟩

/-- `modE1` preserves stable direct summands. -/
theorem modE1_isStableDirectSummand (A : Type u) [Ring A] {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    [AddCommGroup Y] [Module (TriangularExtAlg A)ᵐᵒᵖ Y]
    (h : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ X Y) :
    IsStableDirectSummand Aᵐᵒᵖ (modE1 A X) (modE1 A Y) := by
  rcases h with ⟨P, _, _, hP_fin, hP_proj, hd⟩
  have _ : Module.Projective Aᵐᵒᵖ (modE1 A P) := modE1_projective A P
  have _ : Module.Finite Aᵐᵒᵖ (modE1 A P) := modE1_finite A P
  exact ⟨modE1 A P, inferInstance, inferInstance, inferInstance, inferInstance,
    (modE1_isDirectSummand A hd).of_linearEquiv_right (modE1ProdEquiv A Y P)⟩

/-- `modE1 A (zeroRightMod A U × zeroLeftMod A Z)` is stably isomorphic to `U`. -/
private lemma modE1_prod_zeroLeftMod_isStableDirectSummand (A : Type u) [Ring A]
    (U : Type v) [AddCommGroup U] [Module Aᵐᵒᵖ U]
    (Z : Type u) [AddCommGroup Z] [Module (TrivExtTopAlg A)ᵐᵒᵖ Z] :
    IsStableDirectSummand Aᵐᵒᵖ
      (modE1 A (zeroRightMod A U × zeroLeftMod A Z)) U := by
  have hsub : Subsingleton (modE1 A (zeroLeftMod A Z)) := by
    refine ⟨fun x y ↦ ?_⟩
    rcases x with ⟨_, x₀, rfl⟩
    rcases y with ⟨_, y₀, rfl⟩
    apply Subtype.ext
    apply TriangularMod.ext
    · exact Subsingleton.elim _ _
    · change (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Z) _ +
          op (0 : TrivExtTopAlg A) • x₀.snd =
        (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Z) _ +
          op (0 : TrivExtTopAlg A) • y₀.snd
      simp
  have _ : Module.Projective Aᵐᵒᵖ (modE1 A (zeroLeftMod A Z)) :=
    Module.Projective.of_equiv
      (LinearEquiv.ofSubsingleton (PUnit.{u + 1}) (modE1 A (zeroLeftMod A Z)))
  have _ : Module.Finite Aᵐᵒᵖ (modE1 A (zeroLeftMod A Z)) :=
    ⟨∅, Submodule.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩
  exact ⟨modE1 A (zeroLeftMod A Z), inferInstance, inferInstance, inferInstance, inferInstance,
    (IsDirectSummand.refl Aᵐᵒᵖ _).of_linearEquiv_right
      ((modE1ProdEquiv A (zeroRightMod A U) (zeroLeftMod A Z)).trans
        ((modE1ZeroRightModEquiv A U).prodCongr (LinearEquiv.refl Aᵐᵒᵖ _)))⟩

/-- `zeroRightMod A` preserves direct summands. -/
theorem zeroRightMod_isDirectSummand (A : Type u) [Ring A] {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    (h : IsDirectSummand Aᵐᵒᵖ X Y) :
    IsDirectSummand (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A X) (zeroRightMod A Y) := by
  rcases h with ⟨s, r, hsr⟩
  let sΛ : zeroRightMod A X →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A Y :=
    { toFun := fun x ↦ ⟨s x.fst, PUnit.unit⟩
      map_add' := fun x y ↦ TriangularMod.ext (s.map_add x.fst y.fst) rfl
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        apply TriangularMod.ext
        · exact s.map_smul (op (unop c).fst) x.fst
        · rfl }
  let rΛ : zeroRightMod A Y →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A X :=
    { toFun := fun y ↦ ⟨r y.fst, PUnit.unit⟩
      map_add' := fun y₁ y₂ ↦ TriangularMod.ext (r.map_add y₁.fst y₂.fst) rfl
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply]
        apply TriangularMod.ext
        · exact r.map_smul (op (unop c).fst) y.fst
        · rfl }
  exact ⟨sΛ, rΛ, LinearMap.ext fun x ↦ TriangularMod.ext (LinearMap.congr_fun hsr x.fst) rfl⟩

/-- `zeroRightMod A` distributes over direct products. -/
def zeroRightModProdEquiv (A : Type u) [Ring A] (X : Type v) (Y : Type w)
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y] :
    zeroRightMod A (X × Y) ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      zeroRightMod A X × zeroRightMod A Y where
  toFun z := (⟨z.fst.1, PUnit.unit⟩, ⟨z.fst.2, PUnit.unit⟩)
  invFun p := ⟨(p.1.fst, p.2.fst), PUnit.unit⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### 2. Lemma 3.2: `k`-Delooping Level of Triangular Extension Modules and Algebras -/

section Lemma32

/-- Lemma 3.2(1) lower bound: `k-dell_A M ≤ k-dell_Λ (M, N, f)` for all `(M, N, f)` in `mod Λ`. -/
theorem kdellMod_le_kdellMod_triangularMod
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (k : ℕ) (M : Type w) (N : Type t)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    kdellMod A k M ≤ kdellMod (TriangularExtAlg A) k (TriangularMod A M N f) := by
  intro _ _
  refine le_sInf ?_
  rintro x ⟨n, rfl, Y, _, _, hY_fin, hsum⟩
  have _ : Module.Finite Aᵐᵒᵖ (modE1 A Y) := modE1_finite A Y
  have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A Y) := modE2_finite A Y
  have hY_sum : ∀ (j : ℕ) (hj : 1 ≤ j),
      IsStableDirectSummand Aᵐᵒᵖ (modE1 A (syzygy (TriangularExtAlg A)ᵐᵒᵖ j Y))
        (syzygy Aᵐᵒᵖ j (modE1 A Y)) := by
    intro j hj
    obtain ⟨esyz_Y⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv
      (TriangularExtAlg A)ᵐᵒᵖ j (equivTriangularMod A Y)
    obtain ⟨W_j, _, _, hWj_fin, hWj_sum, _⟩ :=
      exists_syzygy_triangularMod_decomposition R A j hj
        (modE1 A Y) (modE2 A Y) (structMapOfRightMod A Y)
    have hE1_j := modE1_isStableDirectSummand A
      (IsStableDirectSummand.of_linearEquiv_left esyz_Y hWj_sum)
    exact hE1_j.trans (modE1_prod_zeroLeftMod_isStableDirectSummand A
      (syzygy Aᵐᵒᵖ j (modE1 A Y)) W_j)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hleft_eq : syzygy Aᵐᵒᵖ 0 M ≃ₗ[Aᵐᵒᵖ]
        modE1 A (syzygy (TriangularExtAlg A)ᵐᵒᵖ 0 (TriangularMod A M N f)) :=
      (syzygyZeroEquiv Aᵐᵒᵖ M).trans
        ((modE1Equiv (syzygyZeroEquiv _ _)).trans (modE1TriangularModEquiv A f)).symm
    have h0_sum : IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 M)
        (modE1 A (syzygy (TriangularExtAlg A)ᵐᵒᵖ (0 + k) Y)) :=
      IsStableDirectSummand.of_linearEquiv_left hleft_eq (modE1_isStableDirectSummand A hsum)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hright_eq : modE1 A (syzygy (TriangularExtAlg A)ᵐᵒᵖ (0 + 0) Y) ≃ₗ[Aᵐᵒᵖ]
          syzygy Aᵐᵒᵖ (0 + 0) (modE1 A Y) :=
        (modE1Equiv (syzygyZeroEquiv _ Y)).trans (syzygyZeroEquiv Aᵐᵒᵖ (modE1 A Y)).symm
      exact kdellMod_le_of_exists A (modE1 A Y) (h0_sum.of_linearEquiv_right hright_eq)
    · exact kdellMod_le_of_exists A (modE1 A Y)
        (h0_sum.trans (hY_sum (0 + k) (by omega)))
  · obtain ⟨Z_n, _, _, hZn_fin, _, h2_n⟩ :=
      exists_syzygy_triangularMod_decomposition R A n hn_pos M N f
    have hleft_n : IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M)
        (modE1 A (syzygy (TriangularExtAlg A)ᵐᵒᵖ n (TriangularMod A M N f))) :=
      IsStableDirectSummand.of_linearEquiv_left (modE1ZeroRightModEquiv A _).symm
        (modE1_isStableDirectSummand A h2_n)
    have hmid_n : IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M)
        (modE1 A (syzygy (TriangularExtAlg A)ᵐᵒᵖ (n + k) Y)) :=
      hleft_n.trans (modE1_isStableDirectSummand A hsum)
    exact kdellMod_le_of_exists A (modE1 A Y)
      (hmid_n.trans (hY_sum (n + k) (by omega)))

/-- Lemma 3.2(1) sharp upper bound: `k-dell_Λ (M, N, f) ≤ k-dell_A M + 1` for `k ≥ 1`. -/
theorem kdellMod_triangularMod_le_add_one
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (k : ℕ) (hk : 1 ≤ k) (M : Type w) (N : Type t)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    kdellMod (TriangularExtAlg A) k (TriangularMod A M N f) ≤ kdellMod A k M + 1 := by
  intro _ _
  have hbound : ∀ (n : ℕ) (W : Type u) [AddCommGroup W] [Module Aᵐᵒᵖ W] [Module.Finite Aᵐᵒᵖ W],
      IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) (syzygy Aᵐᵒᵖ (n + k) W) →
      kdellMod (TriangularExtAlg A) k (TriangularMod A M N f) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    intro n W _ _ hW_fin hsum
    rcases hsum with ⟨P, _, _, _, hP_proj, hd⟩
    have hd1 : IsDirectSummand Aᵐᵒᵖ
        (syzygy Aᵐᵒᵖ 1 (syzygy Aᵐᵒᵖ n M))
        (syzygy Aᵐᵒᵖ 1 (syzygy Aᵐᵒᵖ (n + k) W × P)) :=
      syzygy_isDirectSummand_of_isDirectSummand Aᵐᵒᵖ 1 hd
    obtain ⟨eprod_W⟩ := syzygy_prod_nonempty_linearEquiv Aᵐᵒᵖ 1 (syzygy Aᵐᵒᵖ (n + k) W) P
    have hsub_P : Subsingleton (syzygy Aᵐᵒᵖ 1 P) := syzygy_subsingleton_of_projective Aᵐᵒᵖ 0
    have hd_dropP : IsDirectSummand Aᵐᵒᵖ
        (syzygy Aᵐᵒᵖ 1 (syzygy Aᵐᵒᵖ (n + k) W) × syzygy Aᵐᵒᵖ 1 P)
        (syzygy Aᵐᵒᵖ 1 (syzygy Aᵐᵒᵖ (n + k) W)) :=
      ⟨LinearMap.fst Aᵐᵒᵖ _ _, LinearMap.inl Aᵐᵒᵖ _ _,
        LinearMap.ext fun p ↦ Prod.ext rfl (hsub_P.elim 0 p.2)⟩
    obtain ⟨eadd_M⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ 1 n M
    obtain ⟨eadd_W⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ 1 (n + k) W
    have heq_M : 1 + n = n + 1 := Nat.add_comm 1 n
    have heq_W : 1 + (n + k) = (n + 1) + k := by omega
    have hd_pure : IsDirectSummand Aᵐᵒᵖ
        (syzygy Aᵐᵒᵖ (n + 1) M) (syzygy Aᵐᵒᵖ ((n + 1) + k) W) :=
      IsDirectSummand.of_linearEquiv_left
        ((syzygyEquivOfEq Aᵐᵒᵖ heq_M M).symm.trans eadd_M)
        (((hd1.of_linearEquiv_right eprod_W).trans hd_dropP).of_linearEquiv_right
          (eadd_W.symm.trans (syzygyEquivOfEq Aᵐᵒᵖ heq_W W)))
    have hR_ds : IsDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
        (zeroRightMod A (syzygy Aᵐᵒᵖ (n + 1) M))
        (zeroRightMod A (syzygy Aᵐᵒᵖ ((n + 1) + k) W)) :=
      zeroRightMod_isDirectSummand A hd_pure
    obtain ⟨Z, _, _, hZ_fin, h1_decomp, _⟩ :=
      exists_syzygy_triangularMod_decomposition R A (n + 1) (by omega) M N f
    have hinf_Z := isInfinitelyDeloopable_zeroLeftMod R A Z ((n + 1) + k) (by omega)
    have hlt_Z : kdellMod (TriangularExtAlg A) ((n + 1) + k) (zeroLeftMod A Z) <
        ((1 : ℕ) : ℕ∞) := by
      rw [hinf_Z]
      exact ENat.natCast_lt_natCast.mpr Nat.one_pos
    rcases sInf_lt_iff.mp hlt_Z with ⟨_, ⟨r, rfl, N₂, _, _, hN₂_fin, hr_Z⟩, hr_lt⟩
    have hr0 : r = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp hr_lt)
    subst hr0
    have hL_sum : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
        (zeroLeftMod A Z) (syzygy (TriangularExtAlg A)ᵐᵒᵖ ((n + 1) + k) N₂) :=
      (IsStableDirectSummand.of_linearEquiv_left
        (syzygyZeroEquiv (TriangularExtAlg A)ᵐᵒᵖ _).symm hr_Z).of_linearEquiv_right
        (syzygyEquivOfEq (TriangularExtAlg A)ᵐᵒᵖ (Nat.zero_add ((n + 1) + k)) N₂)
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A W) :=
      moduleFinite_triangularMod A W PUnit.{u + 1} 0
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ N₂ := hN₂_fin
    obtain ⟨_, _, _, _, _, hW_syz⟩ :=
      exists_syzygy_triangularMod_decomposition R A ((n + 1) + k) (by omega)
        W PUnit.{u + 1} 0
    obtain ⟨eprod⟩ := syzygy_prod_nonempty_linearEquiv (TriangularExtAlg A)ᵐᵒᵖ
      ((n + 1) + k) (zeroRightMod A W) N₂
    have hcomb : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
        (zeroRightMod A (syzygy Aᵐᵒᵖ (n + 1) M) × zeroLeftMod A Z)
        (syzygy (TriangularExtAlg A)ᵐᵒᵖ ((n + 1) + k) (zeroRightMod A W × N₂)) :=
      (isStableDirectSummand_prodMap (hR_ds.isStableDirectSummand.trans hW_syz)
        hL_sum).of_linearEquiv_right eprod.symm
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f) :=
      moduleFinite_triangularMod A M N f
    exact kdellMod_le_of_exists (TriangularExtAlg A) (zeroRightMod A W × N₂)
      (h1_decomp.trans hcomb)
  cases hk_val : kdellMod A k M with
  | top => exact le_top
  | coe d =>
    have hlt : kdellMod A k M < ((d + 1 : ℕ) : ℕ∞) := by
      rw [hk_val]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d)
    rcases sInf_lt_iff.mp hlt with ⟨_, ⟨n, rfl, W, _, _, hW_fin, hsum⟩, hn_lt⟩
    have hn_le : n ≤ d := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hn_lt)
    have hle_succ : ((n + 1 : ℕ) : ℕ∞) ≤ ((d : ℕ) : ℕ∞) + 1 := by
      norm_cast
      omega
    exact (hbound n W hsum).trans hle_succ

/-- Dichotomy of simple right `Λ`-modules: every simple `Λᵐᵒᵖ`-module is isomorphic either to
`(0, S', 0)` for a simple right `B`-module `S'`, or to `(S₀, 0, 0)` for a simple right
`A`-module `S₀`. -/
theorem simple_triangularExtAlg_dichotomy (A : Type u) [Ring A]
    (S : Type v) [AddCommGroup S] [Module (TriangularExtAlg A)ᵐᵒᵖ S]
    [IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ S] :
    (∃ (S' : Type v) (_ : AddCommGroup S') (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ S')
      (_ : IsSimpleModule (TrivExtTopAlg A)ᵐᵒᵖ S'),
      Nonempty (S ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroLeftMod A S')) ∨
    (∃ (S₀ : Type v) (_ : AddCommGroup S₀) (_ : Module Aᵐᵒᵖ S₀)
      (_ : IsSimpleModule Aᵐᵒᵖ S₀),
      Nonempty (S ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A S₀)) := by
  let eS := equivTriangularMod A S
  have hT_simple : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ
      (TriangularMod A (modE1 A S) (modE2 A S) (structMapOfRightMod A S)) :=
    isSimpleModule_of_linearEquiv eS
  let K : Submodule (TriangularExtAlg A)ᵐᵒᵖ
      (TriangularMod A (modE1 A S) (modE2 A S) (structMapOfRightMod A S)) :=
    { carrier := { x | x.fst = 0 }
      add_mem' := fun {x y} hx hy ↦ by
        change x.fst + y.fst = 0
        rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by
        change (op (unop r).fst : Aᵐᵒᵖ) • x.fst = 0
        rw [hx, smul_zero] }
  rcases hT_simple.eq_bot_or_eq_top K with hbot | htop
  · right
    have hE2_sub : Subsingleton (modE2 A S) := by
      refine ⟨fun y₁ y₂ ↦ ?_⟩
      have hy : ∀ y : modE2 A S, y = 0 := fun y ↦ by
        have hmem :
            (⟨0, y⟩ : TriangularMod A (modE1 A S) (modE2 A S) (structMapOfRightMod A S)) ∈ K :=
          rfl
        rw [hbot] at hmem
        exact congr_arg TriangularMod.snd ((Submodule.mem_bot _).mp hmem)
      rw [hy y₁, hy y₂]
    let eR : TriangularMod A (modE1 A S) (modE2 A S) (structMapOfRightMod A S) ≃ₗ[
        (TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A (modE1 A S) :=
      { toFun := fun x ↦ ⟨x.fst, PUnit.unit⟩
        invFun := fun z ↦ ⟨z.fst, 0⟩
        left_inv := fun ⟨m, n⟩ ↦ by
          apply TriangularMod.ext
          · rfl
          · exact Subsingleton.elim _ _
        right_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hzeroR_simple : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A (modE1 A S)) :=
      isSimpleModule_of_linearEquiv eR
    have _ : Nontrivial (zeroRightMod A (modE1 A S)) := hzeroR_simple.nontrivial
    have hE1_simple : IsSimpleModule Aᵐᵒᵖ (modE1 A S) :=
      { exists_pair_ne := by
          obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne (zeroRightMod A (modE1 A S))
          refine ⟨⊥, ⊤, fun h ↦ hz ?_⟩
          apply TriangularMod.ext
          · have hm₁ : z₁.fst ∈ (⊥ : Submodule Aᵐᵒᵖ (modE1 A S)) := h ▸ trivial
            have hm₂ : z₂.fst ∈ (⊥ : Submodule Aᵐᵒᵖ (modE1 A S)) := h ▸ trivial
            rw [(Submodule.mem_bot _).mp hm₁, (Submodule.mem_bot _).mp hm₂]
          · rfl
        eq_bot_or_eq_top := fun N ↦ by
          let N' : Submodule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A (modE1 A S)) :=
            { carrier := { z | z.fst ∈ N }
              add_mem' := fun ha hb ↦ N.add_mem ha hb
              zero_mem' := N.zero_mem
              smul_mem' := fun r {_} hz ↦ N.smul_mem (op (unop r).fst) hz }
          rcases hzeroR_simple.eq_bot_or_eq_top N' with hbot' | htop'
          · left
            rw [eq_bot_iff]
            intro m hm
            have hm' : (⟨m, PUnit.unit⟩ : zeroRightMod A (modE1 A S)) ∈ N' := hm
            rw [hbot'] at hm'
            rw [Submodule.mem_bot]
            exact congr_arg TriangularMod.fst ((Submodule.mem_bot _).mp hm')
          · right
            rw [eq_top_iff]
            intro m _
            have hm' : (⟨m, PUnit.unit⟩ : zeroRightMod A (modE1 A S)) ∈ N' := htop' ▸ trivial
            exact hm' }
    exact ⟨modE1 A S, inferInstance, inferInstance, hE1_simple, ⟨eS.trans eR⟩⟩
  · left
    have hE1_sub : Subsingleton (modE1 A S) := by
      refine ⟨fun x₁ x₂ ↦ ?_⟩
      have hx : ∀ x : modE1 A S, x = 0 := fun x ↦ by
        have hmem :
            (⟨x, 0⟩ : TriangularMod A (modE1 A S) (modE2 A S) (structMapOfRightMod A S)) ∈ K := by
          rw [htop]
          trivial
        exact hmem
      rw [hx x₁, hx x₂]
    let eL : TriangularMod A (modE1 A S) (modE2 A S) (structMapOfRightMod A S) ≃ₗ[
        (TriangularExtAlg A)ᵐᵒᵖ] zeroLeftMod A (modE2 A S) :=
      { toFun := fun x ↦ ⟨PUnit.unit, x.snd⟩
        invFun := fun z ↦ ⟨0, z.snd⟩
        left_inv := fun ⟨m, n⟩ ↦ by
          apply TriangularMod.ext
          · exact Subsingleton.elim _ _
          · rfl
        right_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          apply TriangularMod.ext
          · rfl
          · rw [zeroLeftMod_smul_snd A (modE2 A S) r]
            rcases x with ⟨m, n⟩
            have hm0 : m = 0 := Subsingleton.elim _ _
            subst hm0
            change structMapOfRightMod A S
                ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A (modE1 A S) 0) +
              op (unop r).snd • n = op (unop r).snd • n
            rw [map_zero, smul_zero, map_zero, zero_add] }
    have hzeroL_simple : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A (modE2 A S)) :=
      isSimpleModule_of_linearEquiv eL
    have _ : Nontrivial (zeroLeftMod A (modE2 A S)) := hzeroL_simple.nontrivial
    have hE2_simple : IsSimpleModule (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A S) :=
      { exists_pair_ne := by
          obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne (zeroLeftMod A (modE2 A S))
          refine ⟨⊥, ⊤, fun h ↦ hz ?_⟩
          apply TriangularMod.ext
          · exact Subsingleton.elim _ _
          · have hm₁ : z₁.snd ∈ (⊥ : Submodule (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A S)) := h ▸ trivial
            have hm₂ : z₂.snd ∈ (⊥ : Submodule (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A S)) := h ▸ trivial
            rw [(Submodule.mem_bot _).mp hm₁, (Submodule.mem_bot _).mp hm₂]
        eq_bot_or_eq_top := fun N ↦ by
          let N' : Submodule (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A (modE2 A S)) :=
            { carrier := { z | z.snd ∈ N }
              add_mem' := fun ha hb ↦ N.add_mem ha hb
              zero_mem' := N.zero_mem
              smul_mem' := fun r {z} hz ↦ by
                change (r • z).snd ∈ N
                rw [zeroLeftMod_smul_snd A (modE2 A S) r z]
                exact N.smul_mem (op (unop r).snd) hz }
          rcases hzeroL_simple.eq_bot_or_eq_top N' with hbot' | htop'
          · left
            rw [eq_bot_iff]
            intro m hm
            have hm' : (⟨PUnit.unit, m⟩ : zeroLeftMod A (modE2 A S)) ∈ N' := hm
            rw [hbot'] at hm'
            rw [Submodule.mem_bot]
            exact congr_arg TriangularMod.snd ((Submodule.mem_bot _).mp hm')
          · right
            rw [eq_top_iff]
            intro m _
            have hm' : (⟨PUnit.unit, m⟩ : zeroLeftMod A (modE2 A S)) ∈ N' := htop' ▸ trivial
            exact hm' }
    exact ⟨modE2 A S, inferInstance, inferInstance, hE2_simple, ⟨eS.trans eL⟩⟩

/-- Every simple right `A`-module `S₀` induces a simple right `Λ`-module `(S₀, 0, 0)`. -/
lemma isSimpleModule_zeroRightMod (A : Type u) [Ring A] (S₀ : Type v)
    [AddCommGroup S₀] [Module Aᵐᵒᵖ S₀] [hS₀ : IsSimpleModule Aᵐᵒᵖ S₀] :
    IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A S₀) :=
  { exists_pair_ne := by
      have _ : Nontrivial S₀ := hS₀.nontrivial
      obtain ⟨m₁, m₂, hm⟩ := exists_pair_ne S₀
      refine ⟨⊥, ⊤, fun h ↦ hm ?_⟩
      have hm₁ : (⟨m₁, PUnit.unit⟩ : zeroRightMod A S₀) ∈
          (⊥ : Submodule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A S₀)) := h ▸ trivial
      have hm₂ : (⟨m₂, PUnit.unit⟩ : zeroRightMod A S₀) ∈
          (⊥ : Submodule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A S₀)) := h ▸ trivial
      have h1 : m₁ = 0 := congr_arg TriangularMod.fst ((Submodule.mem_bot _).mp hm₁)
      have h2 : m₂ = 0 := congr_arg TriangularMod.fst ((Submodule.mem_bot _).mp hm₂)
      exact h1.trans h2.symm
    eq_bot_or_eq_top := fun N ↦ by
      let N' : Submodule Aᵐᵒᵖ S₀ :=
        { carrier := { m | (⟨m, PUnit.unit⟩ : zeroRightMod A S₀) ∈ N }
          add_mem' := fun ha hb ↦ N.add_mem ha hb
          zero_mem' := N.zero_mem
          smul_mem' := fun a {m} hm ↦ N.smul_mem (op ⟨unop a, 0, 0⟩) hm }
      rcases hS₀.eq_bot_or_eq_top N' with hbot' | htop'
      · left
        rw [eq_bot_iff]
        rintro ⟨m, ⟨⟩⟩ hm
        have hm' : m ∈ N' := hm
        rw [hbot'] at hm'
        rw [Submodule.mem_bot]
        exact TriangularMod.ext ((Submodule.mem_bot _).mp hm') rfl
      · right
        rw [eq_top_iff]
        rintro ⟨m, ⟨⟩⟩ _
        have hm' : m ∈ N' := htop' ▸ trivial
        exact hm' }

/-- Lemma 3.2(2) lower bound: `k-dell A ≤ k-dell Λ` for every Artin algebra `A` and `k ≥ 1`. -/
theorem kdellAlg_le_kdellAlg_triangularExtAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (k : ℕ) :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    kdellAlg A k ≤ kdellAlg (TriangularExtAlg A) k := by
  intro _ _
  refine iSup_le fun S₀ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hS₀_simple ↦ ?_
  have _ : Module.Finite Aᵐᵒᵖ S₀ := moduleFinite_of_isSimpleModule Aᵐᵒᵖ S₀
  have hzeroS₀_simple : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A S₀) :=
    isSimpleModule_zeroRightMod A S₀
  have hle := WithBot.coe_le_coe.mpr
    (kdellMod_le_kdellMod_triangularMod R A k S₀ PUnit.{u + 1} 0)
  exact hle.trans (le_iSup_of_le (zeroRightMod A S₀) (le_iSup_of_le inferInstance
    (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ
      (zeroRightMod A S₀) ↦ (kdellMod (TriangularExtAlg A) k (zeroRightMod A S₀) : WithBot ℕ∞))
      hzeroS₀_simple))))

/-- Lemma 3.2(2) sharp upper bound: `k-dell Λ ≤ k-dell A + 1` for every Artin algebra `A` and
`k ≥ 1`. -/
theorem kdellAlg_triangularExtAlg_le_add_one
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (k : ℕ) (hk : 1 ≤ k) :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    kdellAlg (TriangularExtAlg A) k ≤ kdellAlg A k + 1 := by
  intro _ _
  refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  rcases simple_triangularExtAlg_dichotomy A S with
    ⟨S', _, _, hS'_simple, ⟨e⟩⟩ | ⟨S₀, _, _, hS₀_simple, ⟨e⟩⟩
  · have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ S' :=
      moduleFinite_of_isSimpleModule (TrivExtTopAlg A)ᵐᵒᵖ S'
    have hkd : kdellMod (TriangularExtAlg A) k S = 0 := by
      rw [kdellMod_eq_of_linearEquiv (TriangularExtAlg A) k e]
      exact isInfinitelyDeloopable_zeroLeftMod R A S' k hk
    rw [hkd]
    have _ : Nontrivial S' := hS'_simple.nontrivial
    have _ : Nontrivial (TrivExtTopAlg A)ᵐᵒᵖ := Module.nontrivial (TrivExtTopAlg A)ᵐᵒᵖ S'
    have htriv_nt : Nontrivial (TrivExtTopAlg A) :=
      ⟨⟨unop (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose,
        unop (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose_spec.choose,
        fun h ↦ (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose_spec.choose_spec
          (unop_injective h)⟩⟩
    have _ : Nontrivial (TopAlg A) := ⟨⟨0, 1, fun h01 ↦ by
      rcases htriv_nt with ⟨⟨x, y, hxy⟩⟩
      apply hxy
      have hzero : ∀ t : TopAlg A, t = 0 := fun t ↦ by
        calc t = t * 1 := (mul_one t).symm
          _ = t * 0 := by rw [← h01]
          _ = 0 := mul_zero t
      apply TrivExtTopAlg.ext'
      · rw [hzero x.fst, hzero y.fst]
      · rw [hzero x.snd, hzero y.snd]⟩⟩
    have _ : Nontrivial A :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congr_arg (topAlgMkHom A) h01)⟩⟩
    have _ : Nontrivial Aᵐᵒᵖ := ⟨⟨op 0, op 1, fun h ↦ zero_ne_one (op_injective h)⟩⟩
    obtain ⟨M₀, hM₀_max⟩ := Ideal.exists_maximal Aᵐᵒᵖ
    have hM₀_simple : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) :=
      isSimpleModule_quotient_of_isMaximal Aᵐᵒᵖ M₀ hM₀_max
    have hle0 : ((0 : ℕ∞) : WithBot ℕ∞) ≤ (kdellMod A k (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) + 1 :=
      le_trans (WithBot.coe_le_coe.mpr bot_le) (le_add_of_nonneg_right zero_le_one)
    have hleS : (kdellMod A k (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) ≤ kdellAlg A k :=
      le_iSup_of_le (Aᵐᵒᵖ ⧸ M₀) (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) ↦
          (kdellMod A k (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞)) hM₀_simple)))
    exact hle0.trans (add_le_add_left hleS 1)
  · have _ : Module.Finite Aᵐᵒᵖ S₀ := moduleFinite_of_isSimpleModule Aᵐᵒᵖ S₀
    rw [kdellMod_eq_of_linearEquiv (TriangularExtAlg A) k e]
    have hle1 : (kdellMod (TriangularExtAlg A) k (zeroRightMod A S₀) : WithBot ℕ∞) ≤
        ((kdellMod A k S₀ + 1 : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (kdellMod_triangularMod_le_add_one R A k hk S₀ PUnit.{u + 1} 0)
    have hleS : (kdellMod A k S₀ : WithBot ℕ∞) ≤ kdellAlg A k :=
      le_iSup_of_le S₀ (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S₀ ↦
          (kdellMod A k S₀ : WithBot ℕ∞)) hS₀_simple)))
    exact hle1.trans (by
      rw [WithBot.coe_add, WithBot.coe_one]
      exact add_le_add_left hleS 1)

end Lemma32

end Papers.arxiv_2406_00253
