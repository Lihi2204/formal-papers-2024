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

public import Papers.arxiv_2406_00253.TensorChainBase

public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Tensor

/-!
# Total Tensor Product of Exact Resolution Chains (Lemma 4.1(1))

This module constructs the total tensor product
`ExactResolutionChain (Λ₁ ⊗[K] Λ₂) (M ⊗[K] N) (a + b)` of two exact resolution chains over `Λ₁`
and `Λ₂` via the total complex `Tot_r = ∏_{p : Fin (r + 1)} C_p ⊗[K] D_{r - p}` (Lemma 4.1(1) of
Ruoyu Guo's *Symmetry of Derived Delooping Level*, `arXiv:2406.00253v2`,
`Submission_v3.tex:498-518`).

## Main declarations

* `tensorExactResolutionChain`: total tensor product of two `ExactResolutionChain`s over `Λ₁`
  and `Λ₂` into an `ExactResolutionChain (Λ₁ ⊗[K] Λ₂) (M ⊗[K] N) (a + b)`.
* `tensorExactResolutionChain_term_prop`: inductive property-transfer principle on each degree-`r`
  term of `tensorExactResolutionChain`.
* `tensorExactResolutionChain_term_linearEquiv`,
  `tensorExactResolutionChain_term_zero_linearEquiv`,
  `tensorExactResolutionChain_term_top_linearEquiv`: explicit `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-linear
  identifications of the degree-`r`, degree-`0`, and degree-`(a + b)` terms with the total
  product over `i + j = r` (`i ≤ a`, `j ≤ b`).

## Source correspondence

* `Submission_v3.tex:498-518` (`arXiv:2406.00253v2`, Section 4):
  * Lemma `\label{lem:tensor product}` (1): exactness and term decomposition of the total tensor
    product chain `0 → C_a ⊗ D_b → ⋯ → ⨁_{i+j=r} C_i ⊗ D_j → ⋯ → C_0 ⊗ D_0 → M ⊗ N → 0`.
-/

namespace Papers.arxiv_2406_00253

open MulOpposite TensorProduct

universe u

section TensorChain

private lemma subsingleton_tensorRight_left (K : Type u) [Field K]
    (X Y : Type u) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [Subsingleton X] : Subsingleton (X ⊗[K] Y) := by
  refine ⟨fun a b ↦ ?_⟩
  have h0 : ∀ z : X ⊗[K] Y, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [Subsingleton.elim x 0, zero_tmul]
    | add u v ihu ihv => rw [ihu, ihv, add_zero]
  rw [h0 a, h0 b]

private lemma subsingleton_tensorRight_right (K : Type u) [Field K]
    (X Y : Type u) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [Subsingleton Y] : Subsingleton (X ⊗[K] Y) := by
  refine ⟨fun a b ↦ ?_⟩
  have h0 : ∀ z : X ⊗[K] Y, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [Subsingleton.elim y 0, tmul_zero]
    | add u v ihu ihv => rw [ihu, ihv, add_zero]
  rw [h0 a, h0 b]

@[reducible]
private noncomputable def doubleTotTerm (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (r : ℕ) : Type u :=
  ∀ p : Fin (r + 1), KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1))

@[instance_reducible]
private noncomputable def doubleTotGrp (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (r : ℕ) : AddCommGroup (doubleTotTerm K Λ₁ Λ₂ C D r) :=
  inferInstance

@[instance_reducible]
private noncomputable def doubleTotMod (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (r : ℕ) : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (doubleTotTerm K Λ₁ Λ₂ C D r) :=
  @Pi.module (Fin (r + 1)) _ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ _ _ fun p ↦
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (C p.1)) (KRightMod K Λ₂ (D (r - p.1)))

private lemma doubleTotFin (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    [∀ i, Module.Finite Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    [∀ j, Module.Finite Λ₂ᵐᵒᵖ (D j)] (r : ℕ) :
    @Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (doubleTotTerm K Λ₁ Λ₂ C D r) _
      (doubleTotGrp K Λ₁ Λ₂ C D r).toAddCommMonoid
      (doubleTotMod K Λ₁ Λ₂ C D r) :=
  let _ := doubleTotMod K Λ₁ Λ₂ C D r
  let _ : ∀ p : Fin (r + 1), Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
      (KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1))) :=
    fun p ↦ moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (C p.1)) (KRightMod K Λ₂ (D (r - p.1)))
  let _ : ∀ p : Fin (r + 1), Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
      (KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1))) :=
    fun p ↦ moduleFinite_tensorRight K Λ₁ Λ₂
      (KRightMod K Λ₁ (C p.1)) (KRightMod K Λ₂ (D (r - p.1)))
  inferInstance

private noncomputable def doubleTotAug (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (aug₁ : C 0 →ₗ[Λ₁ᵐᵒᵖ] M) (aug₂ : D 0 →ₗ[Λ₂ᵐᵒᵖ] N) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
    @LinearMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ _ _ (RingHom.id _)
      (doubleTotTerm K Λ₁ Λ₂ C D 0)
      (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N)
      (doubleTotGrp K Λ₁ Λ₂ C D 0).toAddCommMonoid _
      (doubleTotMod K Λ₁ Λ₂ C D 0) _ :=
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
  let _ := doubleTotMod K Λ₁ Λ₂ C D 0
  let aug₁K : KRightMod K Λ₁ (C 0) →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M :=
    (KRightMod.linearEquiv K Λ₁ M).symm.toLinearMap ∘ₗ
      (aug₁ ∘ₗ (KRightMod.linearEquiv K Λ₁ (C 0)).toLinearMap)
  let aug₂K : KRightMod K Λ₂ (D 0) →ₗ[Λ₂ᵐᵒᵖ] KRightMod K Λ₂ N :=
    (KRightMod.linearEquiv K Λ₂ N).symm.toLinearMap ∘ₗ
      (aug₂ ∘ₗ (KRightMod.linearEquiv K Λ₂ (D 0)).toLinearMap)
  { toFun := fun x ↦ tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K (x 0)
    map_add' := fun x y ↦ map_add (tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K) (x 0) (y 0)
    map_smul' := fun s x ↦ map_smul (tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K) s (x 0) }

private def doubleTotTermCast (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (u : KRightMod K Λ₁ (C i₁) ⊗[K] KRightMod K Λ₂ (D j₁)) :
    KRightMod K Λ₁ (C i₂) ⊗[K] KRightMod K Λ₂ (D j₂) :=
  hi ▸ hj ▸ u

private lemma doubleTotTermCast_add (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (u v : KRightMod K Λ₁ (C i₁) ⊗[K] KRightMod K Λ₂ (D j₁)) :
    doubleTotTermCast K Λ₁ Λ₂ C D hi hj (u + v) =
      doubleTotTermCast K Λ₁ Λ₂ C D hi hj u + doubleTotTermCast K Λ₁ Λ₂ C D hi hj v := by
  subst hi; subst hj; rfl

private lemma doubleTotTermCast_smul (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (s : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)
    (u : KRightMod K Λ₁ (C i₁) ⊗[K] KRightMod K Λ₂ (D j₁)) :
    let _ := moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (C i₁)) (KRightMod K Λ₂ (D j₁))
    let _ := moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (C i₂)) (KRightMod K Λ₂ (D j₂))
    doubleTotTermCast K Λ₁ Λ₂ C D hi hj (s • u) =
      s • doubleTotTermCast K Λ₁ Λ₂ C D hi hj u := by
  subst hi; subst hj; rfl

private lemma doubleTotTermCast_zsmul (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (n : ℤ)
    (u : KRightMod K Λ₁ (C i₁) ⊗[K] KRightMod K Λ₂ (D j₁)) :
    doubleTotTermCast K Λ₁ Λ₂ C D hi hj (n • u) =
      n • doubleTotTermCast K Λ₁ Λ₂ C D hi hj u := by
  subst hi; subst hj; rfl

private lemma doubleTotTermCast_trans (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i₁ i₂ i₃ j₁ j₂ j₃ : ℕ} (hi₁ : i₁ = i₂) (hi₂ : i₂ = i₃)
    (hj₁ : j₁ = j₂) (hj₂ : j₂ = j₃)
    (u : KRightMod K Λ₁ (C i₁) ⊗[K] KRightMod K Λ₂ (D j₁)) :
    doubleTotTermCast K Λ₁ Λ₂ C D hi₂ hj₂ (doubleTotTermCast K Λ₁ Λ₂ C D hi₁ hj₁ u) =
      doubleTotTermCast K Λ₁ Λ₂ C D (hi₁.trans hi₂) (hj₁.trans hj₂) u := by
  subst hi₁; subst hi₂; subst hj₁; subst hj₂; rfl

private lemma doubleTotTermCast_rfl (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i j : ℕ} (hi : i = i) (hj : j = j)
    (u : KRightMod K Λ₁ (C i) ⊗[K] KRightMod K Λ₂ (D j)) :
    doubleTotTermCast K Λ₁ Λ₂ C D hi hj u = u := rfl

private lemma doubleTotTermCast_zero (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂) :
    doubleTotTermCast K Λ₁ Λ₂ C D hi hj 0 = 0 := by
  subst hi; subst hj; rfl

private lemma doubleTotTermCast_d₁ (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    {i j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (f : KRightMod K Λ₁ (C (i + 1)) →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ (C i))
    (u : KRightMod K Λ₁ (C (i + 1)) ⊗[K] KRightMod K Λ₂ (D j₁)) :
    doubleTotTermCast K Λ₁ Λ₂ C D rfl hj
        (tensorRightMap K Λ₁ Λ₂ f
          (LinearMap.id : KRightMod K Λ₂ (D j₁) →ₗ[Λ₂ᵐᵒᵖ] KRightMod K Λ₂ (D j₁)) u) =
      tensorRightMap K Λ₁ Λ₂ f
        (LinearMap.id : KRightMod K Λ₂ (D j₂) →ₗ[Λ₂ᵐᵒᵖ] KRightMod K Λ₂ (D j₂))
        (doubleTotTermCast K Λ₁ Λ₂ C D rfl hj u) := by
  subst hj; rfl

private lemma doubleTotTermCast_d₂ (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (d₂K : ∀ j, KRightMod K Λ₂ (D (j + 1)) →ₗ[Λ₂ᵐᵒᵖ] KRightMod K Λ₂ (D j))
    {i j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (u : KRightMod K Λ₁ (C i) ⊗[K] KRightMod K Λ₂ (D (j₁ + 1))) :
    doubleTotTermCast K Λ₁ Λ₂ C D rfl hj
        (tensorRightMap K Λ₁ Λ₂
          (LinearMap.id : KRightMod K Λ₁ (C i) →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ (C i))
          (d₂K j₁) u) =
      tensorRightMap K Λ₁ Λ₂
        (LinearMap.id : KRightMod K Λ₁ (C i) →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ (C i))
        (d₂K j₂) (doubleTotTermCast K Λ₁ Λ₂ C D rfl (congr_arg (· + 1) hj) u) := by
  subst hj; rfl

private lemma exact_kRightMod {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {X Y Z : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    (f : X →ₗ[Aᵐᵒᵖ] Y) (g : Y →ₗ[Aᵐᵒᵖ] Z)
    (hcomp : g.comp f = 0) (hex : ∀ y, g y = 0 → ∃ x, f x = y) :
    Function.Exact
      (((KRightMod.linearEquiv K A Y).symm.toLinearMap ∘ₗ
        (f ∘ₗ (KRightMod.linearEquiv K A X).toLinearMap)).restrictScalars K)
      (((KRightMod.linearEquiv K A Z).symm.toLinearMap ∘ₗ
        (g ∘ₗ (KRightMod.linearEquiv K A Y).toLinearMap)).restrictScalars K) := by
  intro y
  simp only [LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hy' : g y.toOrig = 0 :=
      (KRightMod.linearEquiv K A Z).symm.injective (hy.trans (map_zero _).symm)
    obtain ⟨x, hx⟩ := hex y.toOrig hy'
    exact ⟨KRightMod.ofOrig x, (KRightMod.linearEquiv K A Y).injective hx⟩
  · subst hx
    have h0 : g (f x.toOrig) = 0 := LinearMap.congr_fun hcomp x.toOrig
    change (KRightMod.linearEquiv K A Z).symm (g (f x.toOrig)) = 0
    rw [h0, map_zero]

private noncomputable def liftKRightMap {K A : Type u} [Ring A]
    {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    (f : X →ₗ[Aᵐᵒᵖ] Y) : KRightMod K A X →ₗ[Aᵐᵒᵖ] KRightMod K A Y :=
  (KRightMod.linearEquiv K A Y).symm.toLinearMap ∘ₗ
    (f ∘ₗ (KRightMod.linearEquiv K A X).toLinearMap)

private noncomputable def dhKMap (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (d₁ : ∀ i, C (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C i) (i j : ℕ) :
    (KRightMod K Λ₁ (C (i + 1)) ⊗[K] KRightMod K Λ₂ (D j)) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (KRightMod K Λ₁ (C i) ⊗[K] KRightMod K Λ₂ (D j)) :=
  tensorRightMap K Λ₁ Λ₂ (liftKRightMap (K := K) (d₁ i)) LinearMap.id

private noncomputable def dvKMap (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (d₂ : ∀ j, D (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D j) (i j : ℕ) :
    (KRightMod K Λ₁ (C i) ⊗[K] KRightMod K Λ₂ (D (j + 1))) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (KRightMod K Λ₁ (C i) ⊗[K] KRightMod K Λ₂ (D j)) :=
  tensorRightMap K Λ₁ Λ₂ LinearMap.id (liftKRightMap (K := K) (d₂ j))

private noncomputable def doubleTotD (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (d₁ : ∀ i, C (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C i)
    (d₂ : ∀ j, D (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D j) (r : ℕ) :
    @LinearMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ _ _ (RingHom.id _)
      (doubleTotTerm K Λ₁ Λ₂ C D (r + 1))
      (doubleTotTerm K Λ₁ Λ₂ C D r)
      (doubleTotGrp K Λ₁ Λ₂ C D (r + 1)).toAddCommMonoid
      (doubleTotGrp K Λ₁ Λ₂ C D r).toAddCommMonoid
      (doubleTotMod K Λ₁ Λ₂ C D (r + 1))
      (doubleTotMod K Λ₁ Λ₂ C D r) :=
  let _ := doubleTotMod K Λ₁ Λ₂ C D (r + 1)
  let _ := doubleTotMod K Λ₁ Λ₂ C D r
  let d₁K : ∀ i, KRightMod K Λ₁ (C (i + 1)) →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ (C i) := fun i ↦
    (KRightMod.linearEquiv K Λ₁ (C i)).symm.toLinearMap ∘ₗ
      (d₁ i ∘ₗ (KRightMod.linearEquiv K Λ₁ (C (i + 1))).toLinearMap)
  let d₂K : ∀ j, KRightMod K Λ₂ (D (j + 1)) →ₗ[Λ₂ᵐᵒᵖ] KRightMod K Λ₂ (D j) := fun j ↦
    (KRightMod.linearEquiv K Λ₂ (D j)).symm.toLinearMap ∘ₗ
      (d₂ j ∘ₗ (KRightMod.linearEquiv K Λ₂ (D (j + 1))).toLinearMap)
  { toFun := fun x p ↦
      have hi0 : p.succ.1 = p.1 + 1 := Fin.val_succ p
      have hj0 : r + 1 - p.succ.1 = r - p.1 := by simp only [Fin.val_succ, Nat.succ_sub_succ]
      have hic : p.castSucc.1 = p.1 := rfl
      have hj : r + 1 - p.castSucc.1 = r - p.1 + 1 := by simp only [Fin.val_castSucc]; omega
      tensorRightMap K Λ₁ Λ₂ (d₁K p.1) LinearMap.id
          (doubleTotTermCast K Λ₁ Λ₂ C D hi0 hj0 (x p.succ)) +
        ((-1 : ℤ) ^ p.1) • tensorRightMap K Λ₁ Λ₂ LinearMap.id (d₂K (r - p.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D hic hj (x p.castSucc))
    map_add' := fun x y ↦ by
      ext p
      dsimp only [Pi.add_apply]
      rw [doubleTotTermCast_add, doubleTotTermCast_add, map_add, map_add, smul_add]
      abel
    map_smul' := fun s x ↦ by
      ext p
      dsimp only [Pi.smul_apply, RingHom.id_apply]
      rw [doubleTotTermCast_smul, doubleTotTermCast_smul, map_smul, map_smul, smul_add, smul_comm] }

private lemma doubleTotD_comp (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (d₁ : ∀ i, C (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C i)
    (d₂ : ∀ j, D (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D j)
    (hd₁ : ∀ i, (d₁ i).comp (d₁ (i + 1)) = 0)
    (hd₂ : ∀ j, (d₂ j).comp (d₂ (j + 1)) = 0) (r : ℕ) :
    let _ := doubleTotMod K Λ₁ Λ₂ C D (r + 2)
    let _ := doubleTotMod K Λ₁ Λ₂ C D r
    (doubleTotD K Λ₁ Λ₂ C D d₁ d₂ r).comp (doubleTotD K Λ₁ Λ₂ C D d₁ d₂ (r + 1)) = 0 := by
  let totMod := doubleTotMod K Λ₁ Λ₂ C D
  let _ := totMod (r + 2); let _ := totMod (r + 1); let _ := totMod r
  let C' : ℕ → Type u := fun i ↦ KRightMod K Λ₁ (C i)
  let D' : ℕ → Type u := fun j ↦ KRightMod K Λ₂ (D j)
  let d₁K : ∀ i, C' (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C' i := fun i ↦ liftKRightMap (K := K) (d₁ i)
  let d₂K : ∀ j, D' (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D' j := fun j ↦ liftKRightMap (K := K) (d₂ j)
  let dh := dhKMap K Λ₁ Λ₂ C D d₁
  let dv := dvKMap K Λ₁ Λ₂ C D d₂
  let dTot := doubleTotD K Λ₁ Λ₂ C D d₁ d₂
  refine LinearMap.ext fun y ↦ funext fun p ↦ ?_
  dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
  let i := p.1
  let j := r - i
  have hj1 : r + 1 - i = j + 1 := by dsimp [i, j]; omega
  have hdh2 : ∀ z : C' (i + 2) ⊗[K] D' j, dh i j (dh (i + 1) j z) = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul c d =>
      change d₁K i (d₁K (i + 1) c) ⊗ₜ[K] d = 0
      have h0 : d₁K i (d₁K (i + 1) c) = 0 := by
        change (KRightMod.linearEquiv K Λ₁ (C i)).symm
          (((d₁ i).comp (d₁ (i + 1))) c.toOrig) = 0
        rw [hd₁ i, LinearMap.zero_apply, map_zero]
      rw [h0, zero_tmul]
  have hdv2 : ∀ z : C' i ⊗[K] D' (j + 2), dv i j (dv i (j + 1) z) = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul c d =>
      change c ⊗ₜ[K] d₂K j (d₂K (j + 1) d) = 0
      have h0 : d₂K j (d₂K (j + 1) d) = 0 := by
        change (KRightMod.linearEquiv K Λ₂ (D j)).symm
          (((d₂ j).comp (d₂ (j + 1))) d.toOrig) = 0
        rw [hd₂ j, LinearMap.zero_apply, map_zero]
      rw [h0, tmul_zero]
  have hcomm_hv : ∀ z : C' (i + 1) ⊗[K] D' (j + 1),
      dh i j (dv (i + 1) j z) = dv i j (dh i (j + 1) z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul c d => rfl
  have hq_eq : p.succ.castSucc = p.castSucc.succ := rfl
  have hj_def : r - p.1 = j := rfl
  have hjS : r + 1 - p.succ.1 = j := by
    simp only [Fin.val_succ, Nat.succ_sub_succ]; exact hj_def
  have hjC : r + 1 - p.castSucc.1 = j + 1 := by
    simp only [Fin.val_castSucc]; exact hj1
  have hzsmul_S : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjS
      (((-1 : ℤ) ^ p.succ.1) •
        tensorRightMap K Λ₁ Λ₂ (LinearMap.id : C' p.succ.1 →ₗ[Λ₁ᵐᵒᵖ] C' p.succ.1)
          (d₂K (r + 1 - p.succ.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_castSucc]; omega) (y p.succ.castSucc))) =
      ((-1 : ℤ) ^ p.succ.1) •
        doubleTotTermCast K Λ₁ Λ₂ C D rfl hjS
          (tensorRightMap K Λ₁ Λ₂ (LinearMap.id : C' p.succ.1 →ₗ[Λ₁ᵐᵒᵖ] C' p.succ.1)
            (d₂K (r + 1 - p.succ.1))
            (doubleTotTermCast K Λ₁ Λ₂ C D rfl
              (by simp only [Fin.val_castSucc]; omega) (y p.succ.castSucc))) :=
    doubleTotTermCast_zsmul K Λ₁ Λ₂ C D rfl hjS ((-1 : ℤ) ^ p.succ.1) _
  have hzsmul_C : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjC
      (((-1 : ℤ) ^ p.castSucc.1) •
        tensorRightMap K Λ₁ Λ₂ (LinearMap.id : C' p.castSucc.1 →ₗ[Λ₁ᵐᵒᵖ] C' p.castSucc.1)
          (d₂K (r + 1 - p.castSucc.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_castSucc]; omega) (y p.castSucc.castSucc))) =
      ((-1 : ℤ) ^ p.castSucc.1) •
        doubleTotTermCast K Λ₁ Λ₂ C D rfl hjC
          (tensorRightMap K Λ₁ Λ₂ (LinearMap.id : C' p.castSucc.1 →ₗ[Λ₁ᵐᵒᵖ] C' p.castSucc.1)
            (d₂K (r + 1 - p.castSucc.1))
            (doubleTotTermCast K Λ₁ Λ₂ C D rfl
              (by simp only [Fin.val_castSucc]; omega) (y p.castSucc.castSucc))) :=
    doubleTotTermCast_zsmul K Λ₁ Λ₂ C D rfl hjC ((-1 : ℤ) ^ p.castSucc.1) _
  have hS : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjS ((dTot (r + 1) y) p.succ) =
      dh (i + 1) j (doubleTotTermCast K Λ₁ Λ₂ C D rfl
        (by simp only [Fin.val_succ]; omega) (y p.succ.succ)) +
      ((-1 : ℤ) ^ (i + 1)) • dv (i + 1) j (doubleTotTermCast K Λ₁ Λ₂ C D rfl
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) (y p.succ.castSucc)) := by
    dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [doubleTotTermCast_add]
    have hL1 : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjS
        (tensorRightMap K Λ₁ Λ₂ (d₁K p.succ.1)
          (LinearMap.id : D' (r + 1 - p.succ.1) →ₗ[Λ₂ᵐᵒᵖ] D' (r + 1 - p.succ.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_succ, Nat.succ_sub_succ]) (y p.succ.succ))) =
        dh (i + 1) j (doubleTotTermCast K Λ₁ Λ₂ C D rfl
          (by simp only [Fin.val_succ]; omega) (y p.succ.succ)) := by
      rw [doubleTotTermCast_d₁, doubleTotTermCast_trans]; rfl
    have hR1 : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjS
        (tensorRightMap K Λ₁ Λ₂ (LinearMap.id : C' p.succ.1 →ₗ[Λ₁ᵐᵒᵖ] C' p.succ.1)
          (d₂K (r + 1 - p.succ.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_castSucc]; omega) (y p.succ.castSucc))) =
        dv (i + 1) j (doubleTotTermCast K Λ₁ Λ₂ C D rfl
          (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) (y p.succ.castSucc)) := by
      rw [doubleTotTermCast_d₂, doubleTotTermCast_trans]; rfl
    exact congr_arg₂ (· + ·) hL1
      (hzsmul_S.trans (congr_arg (fun t ↦ ((-1 : ℤ) ^ (i + 1)) • t) hR1))
  have hC : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjC ((dTot (r + 1) y) p.castSucc) =
      dh i (j + 1) (doubleTotTermCast K Λ₁ Λ₂ C D rfl
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) (y p.castSucc.succ)) +
      ((-1 : ℤ) ^ i) • dv i (j + 1) (doubleTotTermCast K Λ₁ Λ₂ C D rfl
        (by simp only [Fin.val_castSucc]; omega) (y p.castSucc.castSucc)) := by
    dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [doubleTotTermCast_add]
    have hL2 : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjC
        (tensorRightMap K Λ₁ Λ₂ (d₁K p.castSucc.1)
          (LinearMap.id : D' (r + 1 - p.castSucc.1) →ₗ[Λ₂ᵐᵒᵖ] D' (r + 1 - p.castSucc.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_succ, Nat.succ_sub_succ]) (y p.castSucc.succ))) =
        dh i (j + 1) (doubleTotTermCast K Λ₁ Λ₂ C D rfl
          (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) (y p.castSucc.succ)) := by
      rw [doubleTotTermCast_d₁, doubleTotTermCast_trans]; rfl
    have hR2 : doubleTotTermCast K Λ₁ Λ₂ C D rfl hjC
        (tensorRightMap K Λ₁ Λ₂ (LinearMap.id : C' p.castSucc.1 →ₗ[Λ₁ᵐᵒᵖ] C' p.castSucc.1)
          (d₂K (r + 1 - p.castSucc.1))
          (doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_castSucc]; omega) (y p.castSucc.castSucc))) =
        dv i (j + 1) (doubleTotTermCast K Λ₁ Λ₂ C D rfl
          (by simp only [Fin.val_castSucc]; omega) (y p.castSucc.castSucc)) := by
      rw [doubleTotTermCast_d₂, doubleTotTermCast_trans]; rfl
    exact congr_arg₂ (· + ·) hL2 (hzsmul_C.trans (congr_arg (fun t ↦ ((-1 : ℤ) ^ i) • t) hR2))
  change dh i j (doubleTotTermCast K Λ₁ Λ₂ C D rfl hjS ((dTot (r + 1) y) p.succ)) +
      ((-1 : ℤ) ^ i) • dv i j
        (doubleTotTermCast K Λ₁ Λ₂ C D rfl hjC ((dTot (r + 1) y) p.castSucc)) = 0
  rw [hS, hC]
  simp only [map_add, map_zsmul, hdh2, hdv2, hcomm_hv]
  have hcast_pq : doubleTotTermCast K Λ₁ Λ₂ C D rfl
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega :
          r + 2 - p.succ.castSucc.1 = j + 1) (y p.succ.castSucc) =
      doubleTotTermCast K Λ₁ Λ₂ C D rfl
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega :
          r + 2 - p.castSucc.succ.1 = j + 1) (y p.castSucc.succ) := by
    cases hq_eq; rfl
  let term := dv i j (dh i (j + 1)
    (doubleTotTermCast K Λ₁ Λ₂ C D rfl (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      (y p.castSucc.succ)))
  change (0 + ((-1 : ℤ) ^ (i + 1)) • dv i j (dh i (j + 1)
        (doubleTotTermCast K Λ₁ Λ₂ C D rfl
          (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) (y p.succ.castSucc)))) +
      ((-1 : ℤ) ^ i) • (term + ((-1 : ℤ) ^ i) • (0 : C' i ⊗[K] D' j)) = 0
  rw [hcast_pq]; change (0 + ((-1 : ℤ) ^ (i + 1)) • term) +
      ((-1 : ℤ) ^ i) • (term + ((-1 : ℤ) ^ i) • (0 : C' i ⊗[K] D' j)) = 0
  rw [zero_add, smul_zero, add_zero, ← add_smul, show (-1 : ℤ) ^ (i + 1) + (-1 : ℤ) ^ i = 0 by
    rw [pow_succ]; ring, zero_smul]

private lemma doubleTotD_exact (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (aug₁ : C 0 →ₗ[Λ₁ᵐᵒᵖ] M)
    (d₁ : ∀ i, C (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C i)
    (d₂ : ∀ j, D (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D j)
    (haug₁ : Function.Surjective aug₁)
    (h0₁ : aug₁.comp (d₁ 0) = 0)
    (hex0₁ : ∀ x, aug₁ x = 0 → ∃ y, d₁ 0 y = x)
    (hd₁ : ∀ i, (d₁ i).comp (d₁ (i + 1)) = 0)
    (hexd₁ : ∀ i x, d₁ i x = 0 → ∃ y, d₁ (i + 1) y = x)
    (hd₂ : ∀ j, (d₂ j).comp (d₂ (j + 1)) = 0)
    (hexd₂ : ∀ j x, d₂ j x = 0 → ∃ y, d₂ (j + 1) y = x) (r : ℕ)
    (x : doubleTotTerm K Λ₁ Λ₂ C D (r + 1))
    (hdx : doubleTotD K Λ₁ Λ₂ C D d₁ d₂ r x = 0) :
    ∃ y : doubleTotTerm K Λ₁ Λ₂ C D (r + 2), doubleTotD K Λ₁ Λ₂ C D d₁ d₂ (r + 1) y = x := by
  let totTerm := doubleTotTerm K Λ₁ Λ₂ C D
  let totGrp := doubleTotGrp K Λ₁ Λ₂ C D
  let totMod := doubleTotMod K Λ₁ Λ₂ C D
  let dTot := doubleTotD K Λ₁ Λ₂ C D d₁ d₂
  let C' : ℕ → Type u := fun i ↦ KRightMod K Λ₁ (C i)
  let D' : ℕ → Type u := fun j ↦ KRightMod K Λ₂ (D j)
  let aug₁K : C' 0 →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M := liftKRightMap (K := K) aug₁
  let d₁K : ∀ i, C' (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C' i := fun i ↦ liftKRightMap (K := K) (d₁ i)
  let d₂K : ∀ j, D' (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D' j := fun j ↦ liftKRightMap (K := K) (d₂ j)
  let dh := dhKMap K Λ₁ Λ₂ C D d₁
  let dv := dvKMap K Λ₁ Λ₂ C D d₂
  have hex₁K : ∀ i, Function.Exact ((d₁K (i + 1)).restrictScalars K) ((d₁K i).restrictScalars K) :=
    fun i ↦ exact_kRightMod (d₁ (i + 1)) (d₁ i) (hd₁ i) (hexd₁ i)
  have hex₂K : ∀ j, Function.Exact ((d₂K (j + 1)).restrictScalars K) ((d₂K j).restrictScalars K) :=
    fun j ↦ exact_kRightMod (d₂ (j + 1)) (d₂ j) (hd₂ j) (hexd₂ j)
  have hex0₁K : Function.Exact ((d₁K 0).restrictScalars K) (aug₁K.restrictScalars K) :=
    exact_kRightMod (d₁ 0) aug₁ h0₁ hex0₁
  have hdTot_comp : (dTot r).comp (dTot (r + 1)) = 0 :=
    doubleTotD_comp K Λ₁ Λ₂ C D d₁ d₂ hd₁ hd₂ r
  let _ : AddCommGroup (totTerm (r + 2)) := totGrp (r + 2)
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm (r + 2)) := totMod (r + 2)
  let _ : AddCommGroup (totTerm (r + 1)) := totGrp (r + 1)
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm (r + 1)) := totMod (r + 1)
  let _ : AddCommGroup (totTerm r) := totGrp r
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm r) := totMod r
  have hup : ∀ (m : ℕ) (hm : m ≤ r + 2) (x : totTerm (r + 1)),
      dTot r x = 0 → (∀ q : Fin (r + 2), q.1 < r + 2 - m → x q = 0) →
      ∃ y : totTerm (r + 2), dTot (r + 1) y = x := by
    intro m
    induction m with
    | zero =>
      intro _ x _ hx0
      refine ⟨0, ?_⟩
      rw [map_zero]
      ext q
      exact (hx0 q (by omega)).symm
    | succ m ih =>
      intro hm x hdx hxk
      obtain ⟨k, hk_def⟩ : ∃ k, r + 1 - m = k := ⟨r + 1 - m, rfl⟩
      have hk_eq : r + 2 - (m + 1) = k := by omega
      let q₀ : Fin (r + 2) := ⟨k, by omega⟩
      cases k with
      | zero =>
        let p0 : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
        have hp0 : (dTot r x) p0 = 0 := congr_fun hdx p0
        dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk] at hp0
        rw [doubleTotTermCast_rfl, doubleTotTermCast_rfl] at hp0
        change dh 0 r (x p0.succ) + ((-1 : ℤ) ^ 0) • dv 0 r (x p0.castSucc) = 0 at hp0
        rw [pow_zero, one_smul] at hp0
        let xq0 : C' 0 ⊗[K] D' (r + 1) := x q₀
        let fL0 := tensorRightMap K Λ₁ Λ₂ aug₁K (LinearMap.id : D' (r + 1) →ₗ[Λ₂ᵐᵒᵖ] D' (r + 1))
        let fLr := tensorRightMap K Λ₁ Λ₂ aug₁K (LinearMap.id : D' r →ₗ[Λ₂ᵐᵒᵖ] D' r)
        have hdh_kill : ∀ z : C' 1 ⊗[K] D' r, fLr (dh 0 r z) = 0 := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, add_zero]
          | tmul c d =>
            change aug₁K (d₁K 0 c) ⊗ₜ[K] d = 0
            have ha : aug₁K (d₁K 0 c) = 0 := (hex0₁K (d₁K 0 c)).mpr ⟨c, rfl⟩
            rw [ha, zero_tmul]
        have hdv_comm : ∀ z : C' 0 ⊗[K] D' (r + 1), fLr (dv 0 r z) =
            tensorRightMap K Λ₁ Λ₂
              (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M)
              (d₂K r) (fL0 z) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | add u v ihu ihv => simp only [map_add, ihu, ihv]
          | tmul c d => rfl
        have hdv_xq0 : dv 0 r xq0 = - dh 0 r (x p0.succ) :=
          eq_neg_of_add_eq_zero_right hp0
        have h0R : tensorRightMap K Λ₁ Λ₂
            (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M)
            (d₂K r) (fL0 xq0) = 0 := by
          rw [← hdv_comm xq0, hdv_xq0, map_neg, hdh_kill, neg_zero]
        have hexR : Function.Exact
            (tensorRightMap K Λ₁ Λ₂
              (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M) (d₂K (r + 1)))
            (tensorRightMap K Λ₁ Λ₂
              (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M) (d₂K r)) :=
          Module.Flat.lTensor_exact (KRightMod K Λ₁ M) (hex₂K r)
        obtain ⟨u, hu⟩ := (hexR (fL0 xq0)).mp h0R
        let g0 := tensorRightMap K Λ₁ Λ₂ aug₁K (LinearMap.id : D' (r + 2) →ₗ[Λ₂ᵐᵒᵖ] D' (r + 2))
        have hg0_surj : Function.Surjective g0 := by
          intro z
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ ih₁ ih₂ =>
            obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ + w₂, map_add _ _ _⟩
          | tmul m d =>
            obtain ⟨c, hc⟩ := haug₁ m.toOrig
            refine ⟨(KRightMod.ofOrig c : C' 0) ⊗ₜ[K] d, ?_⟩
            have hc' : aug₁K (KRightMod.ofOrig c) = m :=
              (KRightMod.linearEquiv K Λ₁ M).injective hc
            change aug₁K (KRightMod.ofOrig c) ⊗ₜ[K] d = m ⊗ₜ[K] d
            rw [hc']
        obtain ⟨w₀, hw₀⟩ := hg0_surj u
        let r0 : Fin (r + 3) := ⟨0, Nat.zero_lt_succ (r + 2)⟩
        let z₀ : totTerm (r + 2) := fun q ↦
          if hq : q = r0 then
            doubleTotTermCast K Λ₁ Λ₂ C D (by subst hq; rfl)
              (by subst hq; change r + 2 - 0 = r + 2; exact Nat.sub_zero _) w₀
          else 0
        have hdz0 : (dTot (r + 1) z₀) q₀ = dv 0 (r + 1) w₀ := by
          dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
          rw [doubleTotTermCast_rfl, doubleTotTermCast_rfl]
          change dh 0 (r + 1) (z₀ q₀.succ) +
            ((-1 : ℤ) ^ 0) • dv 0 (r + 1) (z₀ q₀.castSucc) = dv 0 (r + 1) w₀
          have hne1 : q₀.succ ≠ r0 := fun h ↦ by
            have hval := congr_arg Fin.val h; change 1 = 0 at hval; omega
          have heq0 : q₀.castSucc = r0 := rfl
          have hz0_apply : z₀ q₀.castSucc = w₀ := by
            dsimp only [z₀]; rw [dite_eq_left_of_eq_true (eq_true heq0), doubleTotTermCast_rfl]
          have hz0_succ : z₀ q₀.succ = 0 := by
            dsimp only [z₀]; exact dite_eq_right_of_eq_false (eq_false hne1)
          rw [hz0_apply, hz0_succ, map_zero, zero_add, pow_zero, one_smul]
        let x₁ := x - dTot (r + 1) z₀
        have hdx1 : dTot r x₁ = 0 := by
          have hd_z0 : dTot r (dTot (r + 1) z₀) = 0 := LinearMap.congr_fun hdTot_comp z₀
          change dTot r (x - dTot (r + 1) z₀) = 0
          rw [map_sub, hdx, hd_z0, sub_self]
        have hcomm_r1 : ∀ z : C' 0 ⊗[K] D' (r + 2), fL0 (dv 0 (r + 1) z) =
            tensorRightMap K Λ₁ Λ₂
              (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M)
              (d₂K (r + 1)) (g0 z) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | add a₁ a₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | tmul c d => rfl
        have hfL0_x1 : fL0 (x₁ q₀) = 0 := by
          change fL0 (x q₀ - (dTot (r + 1) z₀) q₀) = 0
          rw [map_sub, hdz0, hcomm_r1 w₀, hw₀, hu, sub_self]
        have hexL1 : Function.Exact (dh 0 (r + 1)) fL0 :=
          Module.Flat.rTensor_exact (D' (r + 1)) hex0₁K
        obtain ⟨w₁, hw₁⟩ := (hexL1 (x₁ q₀)).mp hfL0_x1
        let r1 : Fin (r + 3) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1))⟩
        let z₁ : totTerm (r + 2) := fun q ↦
          if hq : q = r1 then
            doubleTotTermCast K Λ₁ Λ₂ C D (congr_arg Fin.val hq.symm)
              (by rw [hq]; rfl) w₁
          else 0
        have hdz1 : (dTot (r + 1) z₁) q₀ = x₁ q₀ := by
          dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
          rw [doubleTotTermCast_rfl, doubleTotTermCast_rfl]
          change dh 0 (r + 1) (z₁ q₀.succ) +
            ((-1 : ℤ) ^ 0) • dv 0 (r + 1) (z₁ q₀.castSucc) = x₁ q₀
          have heq1 : q₀.succ = r1 := rfl
          have hne0 : q₀.castSucc ≠ r1 := fun h ↦ by
            have hval := congr_arg Fin.val h; change 0 = 1 at hval; omega
          have hz1_apply : z₁ q₀.succ = w₁ := by
            dsimp only [z₁]; rw [dite_eq_left_of_eq_true (eq_true heq1), doubleTotTermCast_rfl]
          have hz1_cast : z₁ q₀.castSucc = 0 := by
            dsimp only [z₁]; exact dite_eq_right_of_eq_false (eq_false hne0)
          rw [hz1_apply, hz1_cast, map_zero, smul_zero, add_zero, hw₁]
        let x₂ := x₁ - dTot (r + 1) z₁
        have hdx2 : dTot r x₂ = 0 := by
          have hd_z1 : dTot r (dTot (r + 1) z₁) = 0 := LinearMap.congr_fun hdTot_comp z₁
          change dTot r (x₁ - dTot (r + 1) z₁) = 0
          rw [map_sub, hdx1, hd_z1, sub_self]
        have hxk2 : ∀ q : Fin (r + 2), q.1 < r + 2 - m → x₂ q = 0 := by
          intro q hq
          have hq0 : q = q₀ := Fin.ext (by dsimp [q₀]; omega)
          subst hq0
          change x₁ q₀ - (dTot (r + 1) z₁) q₀ = 0
          rw [hdz1, sub_self]
        obtain ⟨y₂, hy₂⟩ := ih (Nat.le_of_succ_le hm) x₂ hdx2 hxk2
        refine ⟨y₂ + z₁ + z₀, ?_⟩
        rw [map_add, map_add, hy₂, sub_add_cancel, sub_add_cancel]
      | succ i =>
        let j := r - i
        have hj1 : r + 1 - i = j + 1 := by omega
        have hj0 : r + 1 - (i + 1) = j := by omega
        have hj0' : r + 2 - (i + 2) = j := by omega
        have hj_def : r - i = j := rfl
        let p : Fin (r + 1) := ⟨i, by omega⟩
        have hp0 : (dTot r x) p = 0 := congr_fun hdx p
        dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk] at hp0
        change dh i j (doubleTotTermCast K Λ₁ Λ₂ C D rfl
              (by simp only [Fin.val_succ, Nat.succ_sub_succ]; exact hj_def) (x p.succ)) +
            ((-1 : ℤ) ^ i) • dv i j (doubleTotTermCast K Λ₁ Λ₂ C D rfl
              (by simp only [Fin.val_castSucc]; exact hj1) (x p.castSucc)) = 0 at hp0
        have hp_cast : x p.castSucc = 0 := hxk p.castSucc (by dsimp [p]; omega)
        have htr_cast : doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_castSucc]; exact hj1) (x p.castSucc) = 0 := by
          rw [hp_cast, doubleTotTermCast_zero]
        rw [htr_cast, map_zero, smul_zero, add_zero] at hp0
        have htr_succ : doubleTotTermCast K Λ₁ Λ₂ C D rfl
            (by simp only [Fin.val_succ, Nat.succ_sub_succ]; exact hj_def) (x p.succ) =
            doubleTotTermCast K Λ₁ Λ₂ C D rfl hj0 (x q₀) := rfl
        rw [htr_succ] at hp0
        have hexH : Function.Exact (dh (i + 1) j) (dh i j) :=
          Module.Flat.rTensor_exact (D' j) (hex₁K i)
        obtain ⟨w, hw⟩ := (hexH _).mp hp0
        let q₁ : Fin (r + 3) := q₀.succ
        let z : totTerm (r + 2) := fun q ↦
          if hq : q = q₁ then
            doubleTotTermCast K Λ₁ Λ₂ C D
              (by rw [hq]; rfl) (by rw [hq]; dsimp [q₁, q₀]; omega) w
          else 0
        have hz_ne : ∀ q : Fin (r + 3), q ≠ q₁ → z q = 0 := fun q hq ↦
          dite_eq_right_of_eq_false (eq_false hq)
        have hdz_lt : ∀ q : Fin (r + 2), q.1 < i + 1 → (dTot (r + 1) z) q = 0 := by
          intro q hq
          have hq1 : q.succ ≠ q₁ := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [q₁, q₀] at this; omega
          have hq2 : q.castSucc ≠ q₁ := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [q₁, q₀] at this; omega
          dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hz_ne q.succ hq1, hz_ne q.castSucc hq2,
            doubleTotTermCast_zero, doubleTotTermCast_zero, map_zero, map_zero,
            smul_zero, add_zero]
        have hdz_q0 : (dTot (r + 1) z) q₀ = x q₀ := by
          have hq2 : q₀.castSucc ≠ q₁ := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [q₁, q₀] at this; omega
          dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hz_ne q₀.castSucc hq2, doubleTotTermCast_zero, map_zero, smul_zero, add_zero]
          have heq_q1 : q₀.succ = q₁ := rfl
          have hz_q1 : z q₀.succ = doubleTotTermCast K Λ₁ Λ₂ C D rfl hj0'.symm w := by
            change (if hq : q₀.succ = q₁ then
              doubleTotTermCast K Λ₁ Λ₂ C D
                (by rw [hq]; rfl) (by rw [hq]; dsimp [q₁, q₀]; omega) w
              else 0) = _
            rw [dite_eq_left_of_eq_true (eq_true heq_q1)]
          rw [hz_q1, doubleTotTermCast_trans]
          have hq0v : q₀.1 = i + 1 := rfl
          have hj_trans : j = r + 1 - q₀.1 := hj0'.symm.trans (by
            rw [hq0v, Nat.succ_sub_succ])
          change tensorRightMap K Λ₁ Λ₂ (d₁K q₀.1)
              (LinearMap.id : D' (r + 1 - q₀.1) →ₗ[Λ₂ᵐᵒᵖ] D' (r + 1 - q₀.1))
              (doubleTotTermCast K Λ₁ Λ₂ C D rfl hj_trans w) = x q₀
          rw [← doubleTotTermCast_d₁,
            show (tensorRightMap K Λ₁ Λ₂ (d₁K q₀.1)
              (LinearMap.id : D' j →ₗ[Λ₂ᵐᵒᵖ] D' j) w) = dh (i + 1) j w from rfl,
            hw, doubleTotTermCast_trans, doubleTotTermCast_rfl]
        let x' := x - dTot (r + 1) z
        have hdx' : dTot r x' = 0 := by
          have hd_z : dTot r (dTot (r + 1) z) = 0 := LinearMap.congr_fun hdTot_comp z
          change dTot r (x - dTot (r + 1) z) = 0
          rw [map_sub, hdx, hd_z, sub_self]
        have hxk' : ∀ q : Fin (r + 2), q.1 < r + 2 - m → x' q = 0 := by
          intro q hq
          have hle : q.1 ≤ i + 1 := by omega
          rcases lt_or_eq_of_le hle with hlt | heq
          · change x q - (dTot (r + 1) z) q = 0
            rw [hxk q (by omega), hdz_lt q hlt, sub_self]
          · have hqq0 : q = q₀ := Fin.ext heq
            subst hqq0
            change x q₀ - (dTot (r + 1) z) q₀ = 0
            rw [hdz_q0, sub_self]
        obtain ⟨y', hy'⟩ := ih (Nat.le_of_succ_le hm) x' hdx' hxk'
        refine ⟨y' + z, ?_⟩
        rw [map_add, hy']
        exact sub_add_cancel x (dTot (r + 1) z)
  exact hup (r + 2) (le_refl (r + 2)) x hdx fun q hq ↦ by omega

private lemma doubleTotProps (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N]
    {a b : ℕ}
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    (sub₁ : ∀ i, a < i → Subsingleton (C i))
    (aug₁ : C 0 →ₗ[Λ₁ᵐᵒᵖ] M)
    (d₁ : ∀ i, C (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C i)
    (haug₁ : Function.Surjective aug₁)
    (h0₁ : aug₁.comp (d₁ 0) = 0)
    (hex0₁ : ∀ x, aug₁ x = 0 → ∃ y, d₁ 0 y = x)
    (hd₁ : ∀ i, (d₁ i).comp (d₁ (i + 1)) = 0)
    (hexd₁ : ∀ i x, d₁ i x = 0 → ∃ y, d₁ (i + 1) y = x)
    (sub₂ : ∀ j, b < j → Subsingleton (D j))
    (aug₂ : D 0 →ₗ[Λ₂ᵐᵒᵖ] N)
    (d₂ : ∀ j, D (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D j)
    (haug₂ : Function.Surjective aug₂)
    (h0₂ : aug₂.comp (d₂ 0) = 0)
    (hex0₂ : ∀ x, aug₂ x = 0 → ∃ y, d₂ 0 y = x)
    (hd₂ : ∀ j, (d₂ j).comp (d₂ (j + 1)) = 0)
    (hexd₂ : ∀ j x, d₂ j x = 0 → ∃ y, d₂ (j + 1) y = x) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
    Subsingleton (doubleTotTerm K Λ₁ Λ₂ C D (0 + (a + b) + 1)) ∧
    Function.Surjective (doubleTotAug K Λ₁ Λ₂ C D aug₁ aug₂) ∧
    (doubleTotAug K Λ₁ Λ₂ C D aug₁ aug₂).comp (doubleTotD K Λ₁ Λ₂ C D d₁ d₂ 0) = 0 ∧
    (∀ x, doubleTotAug K Λ₁ Λ₂ C D aug₁ aug₂ x = 0 →
      ∃ y, doubleTotD K Λ₁ Λ₂ C D d₁ d₂ 0 y = x) ∧
    (∀ r, (doubleTotD K Λ₁ Λ₂ C D d₁ d₂ r).comp (doubleTotD K Λ₁ Λ₂ C D d₁ d₂ (r + 1)) = 0) ∧
    (∀ r x, doubleTotD K Λ₁ Λ₂ C D d₁ d₂ r x = 0 →
      ∃ y, doubleTotD K Λ₁ Λ₂ C D d₁ d₂ (r + 1) y = x) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
  let C' : ℕ → Type u := fun i ↦ KRightMod K Λ₁ (C i)
  let D' : ℕ → Type u := fun j ↦ KRightMod K Λ₂ (D j)
  let totTerm := doubleTotTerm K Λ₁ Λ₂ C D
  let totMod := doubleTotMod K Λ₁ Λ₂ C D
  let augTot := doubleTotAug K Λ₁ Λ₂ C D aug₁ aug₂
  let dTot := doubleTotD K Λ₁ Λ₂ C D d₁ d₂
  let aug₁K : C' 0 →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M := liftKRightMap (K := K) aug₁
  let aug₂K : D' 0 →ₗ[Λ₂ᵐᵒᵖ] KRightMod K Λ₂ N := liftKRightMap (K := K) aug₂
  let d₁K : ∀ i, C' (i + 1) →ₗ[Λ₁ᵐᵒᵖ] C' i := fun i ↦ liftKRightMap (K := K) (d₁ i)
  let d₂K : ∀ j, D' (j + 1) →ₗ[Λ₂ᵐᵒᵖ] D' j := fun j ↦ liftKRightMap (K := K) (d₂ j)
  let dh := dhKMap K Λ₁ Λ₂ C D d₁
  let dv := dvKMap K Λ₁ Λ₂ C D d₂
  have hex0₁K : Function.Exact ((d₁K 0).restrictScalars K) (aug₁K.restrictScalars K) :=
    exact_kRightMod (d₁ 0) aug₁ h0₁ hex0₁
  have hex0₂K : Function.Exact ((d₂K 0).restrictScalars K) (aug₂K.restrictScalars K) :=
    exact_kRightMod (d₂ 0) aug₂ h0₂ hex0₂
  have hsubTot : Subsingleton (totTerm (0 + (a + b) + 1)) := by
    refine ⟨fun x y ↦ funext fun p ↦ ?_⟩
    have hsubp : Subsingleton (C' p.1 ⊗[K] D' (0 + (a + b) + 1 - p.1)) := by
      by_cases hpa : a < p.1
      · have _ : Subsingleton (C p.1) := sub₁ p.1 hpa
        have _ : Subsingleton (C' p.1) :=
          ⟨fun u v ↦ congr_arg KRightMod.ofOrig (Subsingleton.elim u.toOrig v.toOrig)⟩
        exact subsingleton_tensorRight_left K (C' p.1) (D' (0 + (a + b) + 1 - p.1))
      · have hqb : b < 0 + (a + b) + 1 - p.1 := by omega
        have _ : Subsingleton (D (0 + (a + b) + 1 - p.1)) := sub₂ _ hqb
        have _ : Subsingleton (D' (0 + (a + b) + 1 - p.1)) :=
          ⟨fun u v ↦ congr_arg KRightMod.ofOrig (Subsingleton.elim u.toOrig v.toOrig)⟩
        exact subsingleton_tensorRight_right K (C' p.1) (D' (0 + (a + b) + 1 - p.1))
    exact Subsingleton.elim (x p) (y p)
  have haugTot_surj : Function.Surjective augTot := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂
      exact ⟨z₁ + z₂, map_add augTot z₁ z₂⟩
    | tmul m n =>
      obtain ⟨c, hc⟩ := haug₁ m.toOrig
      obtain ⟨d, hd⟩ := haug₂ n.toOrig
      refine ⟨fun (p : Fin 1) ↦ doubleTotTermCast K Λ₁ Λ₂ C D (by omega) (by omega)
        ((KRightMod.ofOrig c : C' 0) ⊗ₜ[K] (KRightMod.ofOrig d : D' 0)), ?_⟩
      dsimp only [augTot, doubleTotAug, LinearMap.coe_mk, AddHom.coe_mk]
      rw [doubleTotTermCast_rfl]
      have h1 : aug₁K (KRightMod.ofOrig c) = m :=
        (KRightMod.linearEquiv K Λ₁ M).injective hc
      have h2 : aug₂K (KRightMod.ofOrig d) = n :=
        (KRightMod.linearEquiv K Λ₂ N).injective hd
      change aug₁K (KRightMod.ofOrig c) ⊗ₜ[K] aug₂K (KRightMod.ofOrig d) = m ⊗ₜ[K] n
      rw [h1, h2]
  have hcomp0Tot : augTot.comp (dTot 0) = 0 := by
    let _ := totMod 1; let _ := totMod 0
    refine LinearMap.ext fun x ↦ ?_
    dsimp only [LinearMap.comp_apply, augTot, doubleTotAug, dTot, doubleTotD,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [doubleTotTermCast_rfl, doubleTotTermCast_rfl]
    change tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K
      (dh 0 0 (x (1 : Fin 2)) + ((-1 : ℤ) ^ 0) • dv 0 0 (x (0 : Fin 2))) = 0
    rw [map_add, map_zsmul]
    have hL : tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K (dh 0 0 (x (1 : Fin 2))) = 0 := by
      induction (x (1 : Fin 2)) using TensorProduct.inductionOn with
      | add u v ihu ihv => simp [map_add, ihu, ihv]
      | tmul c d =>
        change aug₁K (d₁K 0 c) ⊗ₜ[K] aug₂K d = 0
        have ha : aug₁K (d₁K 0 c) = 0 := (hex0₁K (d₁K 0 c)).mpr ⟨c, rfl⟩
        rw [ha, zero_tmul]
    have hR : tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K (dv 0 0 (x (0 : Fin 2))) = 0 := by
      induction (x (0 : Fin 2)) using TensorProduct.inductionOn with
      | add u v ihu ihv => simp [map_add, ihu, ihv]
      | tmul c d =>
        change aug₁K c ⊗ₜ[K] aug₂K (d₂K 0 d) = 0
        have hb : aug₂K (d₂K 0 d) = 0 := (hex0₂K (d₂K 0 d)).mpr ⟨d, rfl⟩
        rw [hb, tmul_zero]
    rw [hL, hR, zsmul_zero, add_zero]
  have hex0Tot : ∀ x, augTot x = 0 → ∃ y, dTot 0 y = x := by
    let _ := totMod 1; let _ := totMod 0
    intro x hx
    let x0 : C' 0 ⊗[K] D' 0 := x 0
    let fL := tensorRightMap K Λ₁ Λ₂ aug₁K (LinearMap.id : D' 0 →ₗ[Λ₂ᵐᵒᵖ] D' 0)
    let fR := tensorRightMap K Λ₁ Λ₂
      (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M) aug₂K
    have hfac : augTot x = fR (fL x0) := by
      dsimp only [augTot, doubleTotAug, LinearMap.coe_mk, AddHom.coe_mk]
      change tensorRightMap K Λ₁ Λ₂ aug₁K aug₂K x0 = fR (fL x0)
      induction x0 using TensorProduct.inductionOn with
      | add u v ihu ihv => simp [map_add, ihu, ihv]
      | tmul c d => rfl
    have h0R : fR (fL x0) = 0 := hfac.symm.trans hx
    have hexR : Function.Exact
        (tensorRightMap K Λ₁ Λ₂
          (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M) (d₂K 0)) fR :=
      Module.Flat.lTensor_exact (KRightMod K Λ₁ M) hex0₂K
    obtain ⟨u, hu⟩ := (hexR (fL x0)).mp h0R
    let g1 := tensorRightMap K Λ₁ Λ₂ aug₁K (LinearMap.id : D' 1 →ₗ[Λ₂ᵐᵒᵖ] D' 1)
    have hg1_surj : Function.Surjective g1 := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ ih₁ ih₂ =>
        obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ + w₂, map_add _ _ _⟩
      | tmul m d =>
        obtain ⟨c, hc⟩ := haug₁ m.toOrig
        refine ⟨(KRightMod.ofOrig c : C' 0) ⊗ₜ[K] d, ?_⟩
        change aug₁K (KRightMod.ofOrig c) ⊗ₜ[K] d = m ⊗ₜ[K] d
        have hc' : aug₁K (KRightMod.ofOrig c) = m :=
          (KRightMod.linearEquiv K Λ₁ M).injective hc
        rw [hc']
    obtain ⟨y₀, hy₀⟩ := hg1_surj u
    have hcomm0_all : ∀ z : C' 0 ⊗[K] D' 1, fL (dv 0 0 z) =
        tensorRightMap K Λ₁ Λ₂
          (LinearMap.id : KRightMod K Λ₁ M →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ M) (d₂K 0) (g1 z) :=
      fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add a₁ a₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | tmul c d => rfl
    have hcomm0 := hcomm0_all y₀
    have hdiff : fL (x0 - dv 0 0 y₀) = 0 := by
      rw [map_sub, hcomm0, hy₀, hu, sub_self]
    have hexL : Function.Exact (dh 0 0) fL := Module.Flat.rTensor_exact (D' 0) hex0₁K
    obtain ⟨y₁, hy₁⟩ := (hexL (x0 - dv 0 0 y₀)).mp hdiff
    let y : totTerm 1 := fun p ↦
      if hp : p.1 = 0 then doubleTotTermCast K Λ₁ Λ₂ C D hp.symm (by omega) y₀
      else doubleTotTermCast K Λ₁ Λ₂ C D (by omega) (by omega) y₁
    have hy_zero : y (0 : Fin 2) = y₀ := by
      change (if hp : (0 : ℕ) = 0 then doubleTotTermCast K Λ₁ Λ₂ C D hp.symm (by omega) y₀
        else doubleTotTermCast K Λ₁ Λ₂ C D (by omega) (by omega) y₁) = y₀
      rw [dite_eq_left_of_eq_true (eq_true rfl)]; rfl
    have hy_one : y (1 : Fin 2) = y₁ := by
      change (if hp : (1 : ℕ) = 0 then doubleTotTermCast K Λ₁ Λ₂ C D hp.symm (by omega) y₀
        else doubleTotTermCast K Λ₁ Λ₂ C D (by omega) (by omega) y₁) = y₁
      rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
    refine ⟨y, funext fun p ↦ ?_⟩
    fin_cases p
    dsimp only [dTot, doubleTotD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [doubleTotTermCast_rfl, doubleTotTermCast_rfl]
    change dh 0 0 (y (1 : Fin 2)) + ((-1 : ℤ) ^ 0) • dv 0 0 (y (0 : Fin 2)) = x0
    rw [hy_one, hy_zero, pow_zero, one_smul, hy₁, sub_add_cancel]
  exact ⟨hsubTot, haugTot_surj, hcomp0Tot, hex0Tot,
    doubleTotD_comp K Λ₁ Λ₂ C D d₁ d₂ hd₁ hd₂,
    doubleTotD_exact K Λ₁ Λ₂ C D aug₁ d₁ d₂ haug₁ h0₁ hex0₁ hd₁ hexd₁ hd₂ hexd₂⟩

private noncomputable def tensorFlatExactSeqWithPack (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ} {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N]
    (s₁ : FlatExactSeq Λ₁ M a) (s₂ : FlatExactSeq Λ₂ N b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
    Σ' (totTerm : ℕ → Type u) (_ : ∀ r, AddCommGroup (totTerm r))
      (_ : ∀ r, Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm r))
      (_ : ∀ r, Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm r)),
      ExactResolutionChain (Λ₁ ⊗[K] Λ₂)
        (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) (a + b) :=
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
  let _ := s₁.hGrp; let _ := s₁.hMod; let _ := s₁.hFin
  let _ := s₂.hGrp; let _ := s₂.hMod; let _ := s₂.hFin
  have hp := doubleTotProps K Λ₁ Λ₂ s₁.term s₂.term
    s₁.sub_gt s₁.aug s₁.d s₁.aug_surj s₁.comp0 s₁.exact0 s₁.d_comp s₁.exact_d
    s₂.sub_gt s₂.aug s₂.d s₂.aug_surj s₂.comp0 s₂.exact0 s₂.d_comp s₂.exact_d
  ⟨doubleTotTerm K Λ₁ Λ₂ s₁.term s₂.term,
   doubleTotGrp K Λ₁ Λ₂ s₁.term s₂.term,
   doubleTotMod K Λ₁ Λ₂ s₁.term s₂.term,
   doubleTotFin K Λ₁ Λ₂ s₁.term s₂.term,
   exactResolutionChainOfFlat
     (doubleTotTerm K Λ₁ Λ₂ s₁.term s₂.term)
     (doubleTotGrp K Λ₁ Λ₂ s₁.term s₂.term)
     (doubleTotMod K Λ₁ Λ₂ s₁.term s₂.term)
     (doubleTotFin K Λ₁ Λ₂ s₁.term s₂.term)
     (doubleTotD K Λ₁ Λ₂ s₁.term s₂.term s₁.d s₂.d) hp.2.2.2.2.1 hp.2.2.2.2.2
     (a + b) 0 hp.1 (doubleTotAug K Λ₁ Λ₂ s₁.term s₂.term s₁.aug s₂.aug)
     hp.2.1 hp.2.2.1 hp.2.2.2.1⟩

private lemma tensorFlatExactSeqWithPack_termPack (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ} {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N]
    (s₁ : FlatExactSeq Λ₁ M a) (s₂ : FlatExactSeq Λ₂ N b)
    (r : ℕ) (hr : r ≤ a + b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
    (tensorFlatExactSeqWithPack K Λ₁ Λ₂ s₁ s₂).2.2.2.2.termPack r hr =
      let _ := s₁.hGrp; let _ := s₁.hMod; let _ := s₁.hFin
      let _ := s₂.hGrp; let _ := s₂.hMod; let _ := s₂.hFin
      ⟨doubleTotTerm K Λ₁ Λ₂ s₁.term s₂.term r,
        doubleTotGrp K Λ₁ Λ₂ s₁.term s₂.term r,
        doubleTotMod K Λ₁ Λ₂ s₁.term s₂.term r,
        doubleTotFin K Λ₁ Λ₂ s₁.term s₂.term r⟩ := by
  unfold tensorFlatExactSeqWithPack
  dsimp only
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
  let _ := s₁.hGrp; let _ := s₁.hMod; let _ := s₁.hFin
  let _ := s₂.hGrp; let _ := s₂.hMod; let _ := s₂.hFin
  have hp := doubleTotProps K Λ₁ Λ₂ s₁.term s₂.term
    s₁.sub_gt s₁.aug s₁.d s₁.aug_surj s₁.comp0 s₁.exact0 s₁.d_comp s₁.exact_d
    s₂.sub_gt s₂.aug s₂.d s₂.aug_surj s₂.comp0 s₂.exact0 s₂.d_comp s₂.exact_d
  have h0 := exactResolutionChainOfFlat_termPack
    (doubleTotTerm K Λ₁ Λ₂ s₁.term s₂.term)
    (doubleTotGrp K Λ₁ Λ₂ s₁.term s₂.term)
    (doubleTotMod K Λ₁ Λ₂ s₁.term s₂.term)
    (doubleTotFin K Λ₁ Λ₂ s₁.term s₂.term)
    (doubleTotD K Λ₁ Λ₂ s₁.term s₂.term s₁.d s₂.d) hp.2.2.2.2.1 hp.2.2.2.2.2
    (a + b) 0 hp.1 (doubleTotAug K Λ₁ Λ₂ s₁.term s₂.term s₁.aug s₂.aug)
    hp.2.1 hp.2.2.1 hp.2.2.2.1 r hr
  have hcongr : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ →
      (⟨doubleTotTerm K Λ₁ Λ₂ s₁.term s₂.term k₁,
        doubleTotGrp K Λ₁ Λ₂ s₁.term s₂.term k₁,
        doubleTotMod K Λ₁ Λ₂ s₁.term s₂.term k₁,
        doubleTotFin K Λ₁ Λ₂ s₁.term s₂.term k₁⟩ : FiniteRightModule (Λ₁ ⊗[K] Λ₂)) =
      ⟨doubleTotTerm K Λ₁ Λ₂ s₁.term s₂.term k₂,
        doubleTotGrp K Λ₁ Λ₂ s₁.term s₂.term k₂,
        doubleTotMod K Λ₁ Λ₂ s₁.term s₂.term k₂,
        doubleTotFin K Λ₁ Λ₂ s₁.term s₂.term k₂⟩ := by
    rintro _ _ rfl; rfl
  exact h0.trans (hcongr (zero_add r))

/-- Total tensor product `ExactResolutionChain (Λ₁ ⊗[K] Λ₂) (M ⊗[K] N) (a + b)` of two exact
resolution chains `ch₁ : ExactResolutionChain Λ₁ M a` and `ch₂ : ExactResolutionChain Λ₂ N b`,
built from the total complex `Tot_r = ∏_{p : Fin (r + 1)} C_{p} ⊗[K] D_{r - p}`. -/
private noncomputable def tensorExactResolutionChainKWithPack (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ} {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
    Σ' (totTerm : ℕ → Type u) (_ : ∀ r, AddCommGroup (totTerm r))
      (_ : ∀ r, Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm r))
      (_ : ∀ r, Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (totTerm r)),
      ExactResolutionChain (Λ₁ ⊗[K] Λ₂)
        (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) (a + b) :=
  tensorFlatExactSeqWithPack K Λ₁ Λ₂
    (flatExactSeqOfExactResolutionChain ch₁).1
    (flatExactSeqOfExactResolutionChain ch₂).1

private noncomputable def tensorExactResolutionChainK (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ} {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
    ExactResolutionChain (Λ₁ ⊗[K] Λ₂) (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) (a + b) :=
  (tensorExactResolutionChainKWithPack K Λ₁ Λ₂ ch₁ ch₂).2.2.2.2

/-- Total tensor product `ExactResolutionChain (Λ₁ ⊗[K] Λ₂) (M ⊗[K] N) (a + b)` of two exact
resolution chains `ch₁ : ExactResolutionChain Λ₁ M a` and `ch₂ : ExactResolutionChain Λ₂ N b`. -/
public noncomputable def tensorExactResolutionChain (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ}
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    ExactResolutionChain (Λ₁ ⊗[K] Λ₂) (M ⊗[K] N) (a + b) :=
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M) (KRightMod K Λ₂ N)
  let eMN : (KRightMod K Λ₁ M ⊗[K] KRightMod K Λ₂ N) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) :=
    { toFun := tensorRightMap K Λ₁ Λ₂
        (KRightMod.linearEquiv K Λ₁ M).toLinearMap (KRightMod.linearEquiv K Λ₂ N).toLinearMap
      invFun := tensorRightMap K Λ₁ Λ₂
        (KRightMod.linearEquiv K Λ₁ M).symm.toLinearMap
        (KRightMod.linearEquiv K Λ₂ N).symm.toLinearMap
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | tmul m n => rfl
      right_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | tmul m n => rfl
      map_add' := map_add _
      map_smul' := (tensorRightMap K Λ₁ Λ₂
        (KRightMod.linearEquiv K Λ₁ M).toLinearMap
        (KRightMod.linearEquiv K Λ₂ N).toLinearMap).map_smul }
  exactResolutionChainCongr eMN (tensorExactResolutionChainK K Λ₁ Λ₂ ch₁ ch₂)

private lemma prop_fin_pi {S : Type u} [Ring S]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module Sᵐᵒᵖ X] [Module.Finite Sᵐᵒᵖ X], Prop)
    (hpunit : P PUnit.{u + 1})
    (hequiv : ∀ (X Y : Type u) [AddCommGroup X] [Module Sᵐᵒᵖ X] [Module.Finite Sᵐᵒᵖ X]
      [AddCommGroup Y] [Module Sᵐᵒᵖ Y] [Module.Finite Sᵐᵒᵖ Y],
      (X ≃ₗ[Sᵐᵒᵖ] Y) → P Y → P X)
    (hprod : ∀ (X₁ X₂ : Type u) [AddCommGroup X₁] [Module Sᵐᵒᵖ X₁] [Module.Finite Sᵐᵒᵖ X₁]
      [AddCommGroup X₂] [Module Sᵐᵒᵖ X₂] [Module.Finite Sᵐᵒᵖ X₂],
      P X₁ → P X₂ → P (X₁ × X₂))
    (n : ℕ) (X : Fin n → Type u)
    [∀ p, AddCommGroup (X p)] [∀ p, Module Sᵐᵒᵖ (X p)] [∀ p, Module.Finite Sᵐᵒᵖ (X p)]
    (hX : ∀ p, P (X p)) :
    P (∀ p : Fin n, X p) := by
  induction n with
  | zero =>
    let e0 : (∀ p : Fin 0, X p) ≃ₗ[Sᵐᵒᵖ] PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit, invFun := fun _ p ↦ p.elim0,
        left_inv := fun f ↦ funext fun p ↦ p.elim0, right_inv := fun ⟨⟩ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact hequiv _ _ e0 hpunit
  | succ n ih =>
    let eCons : (∀ p : Fin (n + 1), X p) ≃ₗ[Sᵐᵒᵖ] (X 0 × ∀ p : Fin n, X p.succ) :=
      { toFun := fun f ↦ (f 0, fun p ↦ f p.succ), invFun := fun q ↦ Fin.cases q.1 q.2,
        left_inv := fun f ↦ funext fun p ↦ Fin.cases rfl (fun _ ↦ rfl) p,
        right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact hequiv _ _ eCons (hprod _ _ (hX 0) (ih (fun p ↦ X p.succ) (fun p ↦ hX p.succ)))

private lemma doubleTotTerm_prop (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X], Prop)
    (hpunit : P PUnit.{u + 1})
    (hequiv : ∀ (X Y : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [AddCommGroup Y] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ Y]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ Y],
      (X ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] Y) → P Y → P X)
    (hprod : ∀ (X₁ X₂ : Type u) [AddCommGroup X₁] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₁]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₁]
      [AddCommGroup X₂] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₂]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₂],
      P X₁ → P X₂ → P (X₁ × X₂))
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module Λ₁ᵐᵒᵖ (C i)]
    [∀ i, Module.Finite Λ₁ᵐᵒᵖ (C i)]
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module Λ₂ᵐᵒᵖ (D j)]
    [∀ j, Module.Finite Λ₂ᵐᵒᵖ (D j)]
    (r : ℕ)
    (hCD : ∀ p : Fin (r + 1),
      P (KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1)))) :
    @P (doubleTotTerm K Λ₁ Λ₂ C D r)
      (doubleTotGrp K Λ₁ Λ₂ C D r)
      (doubleTotMod K Λ₁ Λ₂ C D r)
      (doubleTotFin K Λ₁ Λ₂ C D r) := by
  let _ : ∀ p : Fin (r + 1), Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
      (KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1))) :=
    fun p ↦ moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (C p.1)) (KRightMod K Λ₂ (D (r - p.1)))
  let _ : ∀ p : Fin (r + 1), Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
      (KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1))) :=
    fun p ↦ moduleFinite_tensorRight K Λ₁ Λ₂
      (KRightMod K Λ₁ (C p.1)) (KRightMod K Λ₂ (D (r - p.1)))
  exact prop_fin_pi P hpunit hequiv hprod (r + 1)
    (fun p ↦ KRightMod K Λ₁ (C p.1) ⊗[K] KRightMod K Λ₂ (D (r - p.1))) hCD

private lemma termPack_congr_tensor {S : Type u} [Ring S]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module Sᵐᵒᵖ X] [Module.Finite Sᵐᵒᵖ X], Prop)
    {X₁ : Type u} [g₁ : AddCommGroup X₁] [m₁ : Module Sᵐᵒᵖ X₁] [f₁ : Module.Finite Sᵐᵒᵖ X₁]
    {fp₂ : FiniteRightModule S}
    (h : (⟨X₁, g₁, m₁, f₁⟩ : FiniteRightModule S) = fp₂)
    (h1 : P X₁) :
    @P fp₂.carrier fp₂.addCommGroup fp₂.module fp₂.finite := by
  have h1' : @P (⟨X₁, g₁, m₁, f₁⟩ : FiniteRightModule S).carrier
      (⟨X₁, g₁, m₁, f₁⟩ : FiniteRightModule S).addCommGroup
      (⟨X₁, g₁, m₁, f₁⟩ : FiniteRightModule S).module
      (⟨X₁, g₁, m₁, f₁⟩ : FiniteRightModule S).finite := h1
  cases h; exact h1'

private lemma tensorTerm_prop_congr {K : Type u} [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X], Prop)
    {fp₁ fp₂ : FiniteRightModule Λ₁} (h₁ : fp₁ = fp₂)
    {gq₁ gq₂ : FiniteRightModule Λ₂} (h₂ : gq₁ = gq₂)
    (hP : let _ := fp₂.addCommGroup; let _ := fp₂.module; let _ := fp₂.finite
      let _ := gq₂.addCommGroup; let _ := gq₂.module; let _ := gq₂.finite
      P (KRightMod K Λ₁ fp₂.carrier ⊗[K] KRightMod K Λ₂ gq₂.carrier)) :
    let _ := fp₁.addCommGroup; let _ := fp₁.module; let _ := fp₁.finite
    let _ := gq₁.addCommGroup; let _ := gq₁.module; let _ := gq₁.finite
    P (KRightMod K Λ₁ fp₁.carrier ⊗[K] KRightMod K Λ₂ gq₁.carrier) := by
  cases h₁; cases h₂; exact hP

private def subsingletonLinearEquivPUnit (S : Type u) [Ring S] (X : Type u) [AddCommGroup X]
    [Module Sᵐᵒᵖ X] [Subsingleton X] : X ≃ₗ[Sᵐᵒᵖ] PUnit.{u + 1} where
  toFun _ := PUnit.unit; invFun _ := 0
  left_inv _ := Subsingleton.elim _ _; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Property-transfer principle for any degree-`r` term of `tensorExactResolutionChain`:
if `P` holds on `PUnit`, respects `LinearEquiv`, and is closed under binary products, then `P`
holds on `(tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).term r hr` whenever it holds on each
tensor factor `KRightMod K Λ₁ (ch₁.term i hi) ⊗[K] KRightMod K Λ₂ (ch₂.term j hj)` with
`i + j = r`. -/
public lemma tensorExactResolutionChain_term_prop (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (P : ∀ (X : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X], Prop)
    (hpunit : P PUnit.{u + 1})
    (hequiv : ∀ (X Y : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [AddCommGroup Y] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ Y]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ Y],
      (X ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] Y) → P Y → P X)
    (hprod : ∀ (X₁ X₂ : Type u) [AddCommGroup X₁] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₁]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₁]
      [AddCommGroup X₂] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₂]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X₂],
      P X₁ → P X₂ → P (X₁ × X₂))
    {a b : ℕ}
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b)
    (r : ℕ) (hr : r ≤ a + b)
    (hten : ∀ (i : ℕ) (hi : i ≤ a) (j : ℕ) (hj : j ≤ b), i + j = r →
      P (KRightMod K Λ₁ (ch₁.term i hi) ⊗[K] KRightMod K Λ₂ (ch₂.term j hj))) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    P ((tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).term r hr) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  dsimp only
  let fs₁ := flatExactSeqOfExactResolutionChain ch₁
  let fs₂ := flatExactSeqOfExactResolutionChain ch₂
  let _ := fs₁.1.hGrp; let _ := fs₁.1.hMod; let _ := fs₁.1.hFin
  let _ := fs₂.1.hGrp; let _ := fs₂.1.hMod; let _ := fs₂.1.hFin
  have ht : (tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).termPack r hr =
      (tensorExactResolutionChainK K Λ₁ Λ₂ ch₁ ch₂).termPack r hr := by
    unfold tensorExactResolutionChain; exact exactResolutionChainCongr_termPack _ _ r hr
  have hpack : (tensorExactResolutionChainK K Λ₁ Λ₂ ch₁ ch₂).termPack r hr =
      ⟨doubleTotTerm K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r,
        doubleTotGrp K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r,
        doubleTotMod K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r,
        doubleTotFin K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r⟩ := by
    unfold tensorExactResolutionChainK tensorExactResolutionChainKWithPack
    exact tensorFlatExactSeqWithPack_termPack K Λ₁ Λ₂ fs₁.1 fs₂.1 r hr
  have htot := ht.trans hpack
  have hgoal : @P (doubleTotTerm K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r)
      (doubleTotGrp K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r)
      (doubleTotMod K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r)
      (doubleTotFin K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r) := by
    refine doubleTotTerm_prop K Λ₁ Λ₂ P hpunit hequiv hprod fs₁.1.term fs₂.1.term r fun p ↦ ?_
    by_cases hpa : p.1 ≤ a
    · by_cases hqb : r - p.1 ≤ b
      · exact tensorTerm_prop_congr Λ₁ Λ₂ P (fs₁.2 p.1 hpa).symm (fs₂.2 (r - p.1) hqb).symm
          (hten p.1 hpa (r - p.1) hqb (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)))
      · have _ : Subsingleton (fs₂.1.term (r - p.1)) := fs₂.1.sub_gt (r - p.1) (not_le.mp hqb)
        have _ : Subsingleton (KRightMod K Λ₂ (fs₂.1.term (r - p.1))) :=
          ⟨fun u v ↦ congr_arg KRightMod.ofOrig (Subsingleton.elim u.toOrig v.toOrig)⟩
        have _ : Subsingleton
            (KRightMod K Λ₁ (fs₁.1.term p.1) ⊗[K] KRightMod K Λ₂ (fs₂.1.term (r - p.1))) :=
          subsingleton_tensorRight_right K _ _
        exact hequiv _ _ (subsingletonLinearEquivPUnit (Λ₁ ⊗[K] Λ₂) _) hpunit
    · have _ : Subsingleton (fs₁.1.term p.1) := fs₁.1.sub_gt p.1 (not_le.mp hpa)
      have _ : Subsingleton (KRightMod K Λ₁ (fs₁.1.term p.1)) :=
        ⟨fun u v ↦ congr_arg KRightMod.ofOrig (Subsingleton.elim u.toOrig v.toOrig)⟩
      have _ : Subsingleton
          (KRightMod K Λ₁ (fs₁.1.term p.1) ⊗[K] KRightMod K Λ₂ (fs₂.1.term (r - p.1))) :=
        subsingleton_tensorRight_left K _ _
      exact hequiv _ _ (subsingletonLinearEquivPUnit (Λ₁ ⊗[K] Λ₂) _) hpunit
  exact termPack_congr_tensor P htot.symm hgoal

private lemma cast_apply_eq {α : Type*} {F : α → Type*} {x₁ x₂ : α} (h : x₁ = x₂)
    (f : ∀ x, F x) : cast (congrArg F h) (f x₁) = f x₂ := by subst h; rfl

private lemma apply_cast_symm {α β S : Type*} [Ring S] {F : α → Type*} {G : β → Type*}
    [∀ x, AddCommGroup (F x)] [∀ x, Module S (F x)]
    [∀ y, AddCommGroup (G y)] [∀ y, Module S (G y)]
    (f : β → α) (eTerm : ∀ y : β, F (f y) ≃ₗ[S] G y)
    {y₁ y₂ : β} (hy : y₁ = y₂) (hx : f y₁ = f y₂) (g : ∀ y, G y) :
    eTerm y₂ (cast (congrArg F hx) ((eTerm y₁).symm (g y₁))) = g y₂ := by
  subst hy; rw [cast_eq, (eTerm _).apply_symm_apply]

private noncomputable def piLinearEquivOfSubsingleton {S : Type*} [Ring S]
    {α β : Type*} (F : α → Type*) (G : β → Type*)
    [∀ x, AddCommGroup (F x)] [∀ x, Module S (F x)]
    [∀ y, AddCommGroup (G y)] [∀ y, Module S (G y)]
    (good : α → Prop) [DecidablePred good]
    (hsub : ∀ x, ¬ good x → Subsingleton (F x))
    (eIdx : {x : α // good x} ≃ β)
    (eTerm : ∀ y : β, F (eIdx.symm y).1 ≃ₗ[S] G y) :
    (∀ x, F x) ≃ₗ[S] (∀ y, G y) where
  toFun f y := eTerm y (f (eIdx.symm y).1)
  invFun g x :=
    if hx : good x then
      cast (congrArg F (congr_arg Subtype.val (eIdx.symm_apply_apply ⟨x, hx⟩)))
        ((eTerm (eIdx ⟨x, hx⟩)).symm (g (eIdx ⟨x, hx⟩)))
    else 0
  left_inv f := funext fun x ↦ by
    dsimp only
    by_cases hx : good x
    · rw [dite_eq_left_of_eq_true (eq_true hx), (eTerm _).symm_apply_apply]
      exact cast_apply_eq (congr_arg Subtype.val (eIdx.symm_apply_apply ⟨x, hx⟩)) f
    · rw [dite_eq_right_of_eq_false (eq_false hx)]
      exact (hsub x hx).elim _ _
  right_inv g := funext fun y ↦ by
    dsimp only
    have hx : good (eIdx.symm y).1 := (eIdx.symm y).2
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact apply_cast_symm (fun z ↦ (eIdx.symm z).1) eTerm
      (eIdx.apply_symm_apply y)
      (congr_arg Subtype.val (eIdx.symm_apply_apply ⟨(eIdx.symm y).1, hx⟩)) g
  map_add' _ _ := funext fun y ↦ (eTerm y).map_add _ _
  map_smul' s _ := funext fun y ↦ (eTerm y).map_smul s _

private noncomputable def piUniqueLinearEquiv {S : Type*} [Ring S]
    {α : Type*} (G : α → Type*) [∀ x, AddCommGroup (G x)] [∀ x, Module S (G x)]
    (x₀ : α) (hx : ∀ x, x = x₀) : (∀ x, G x) ≃ₗ[S] G x₀ where
  toFun f := f x₀
  invFun v x := cast (congrArg G (hx x).symm) v
  left_inv f := funext fun x ↦ by have h := hx x; subst h; dsimp only; rw [cast_eq]
  right_inv _ := by dsimp only; rw [cast_eq]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fs_termPack_eq_of_eq {A : Type u} [Ring A] {n : ℕ}
    {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] (fs : FlatExactSeq A M n)
    {j₁ j₂ : ℕ} (hj : j₁ = j₂) :
    (⟨fs.term j₁, fs.hGrp j₁, fs.hMod j₁, fs.hFin j₁⟩ : FiniteRightModule A) =
      ⟨fs.term j₂, fs.hGrp j₂, fs.hMod j₂, fs.hFin j₂⟩ := by subst hj; rfl

private def tensorTermEquivCongr {K : Type u} [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {fp₁ fp₂ : FiniteRightModule Λ₁} (h₁ : fp₁ = fp₂)
    {gq₁ gq₂ : FiniteRightModule Λ₂} (h₂ : gq₁ = gq₂) :
    let _ := fp₁.addCommGroup; let _ := fp₁.module
    let _ := gq₁.addCommGroup; let _ := gq₁.module
    let _ := fp₂.addCommGroup; let _ := fp₂.module
    let _ := gq₂.addCommGroup; let _ := gq₂.module
    (KRightMod K Λ₁ fp₁.carrier ⊗[K] KRightMod K Λ₂ gq₁.carrier) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (KRightMod K Λ₁ fp₂.carrier ⊗[K] KRightMod K Λ₂ gq₂.carrier) := by
  cases h₁; cases h₂; exact LinearEquiv.refl _ _

/-- The degree-`r` term of `tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂` is
`(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-linearly equivalent to the product of tensor products
`KRightMod K Λ₁ (ch₁.term i _) ⊗[K] KRightMod K Λ₂ (ch₂.term j _)` indexed by pairs
`(i, j) : Fin (a + 1) × Fin (b + 1)` satisfying `i + j = r`. -/
public theorem tensorExactResolutionChain_term_linearEquiv (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ}
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b)
    (r : ℕ) (hr : r ≤ a + b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    Nonempty ((tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).term r hr ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (∀ p : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = r},
        KRightMod K Λ₁ (ch₁.term p.1.1.1 (Nat.lt_succ_iff.mp p.1.1.2)) ⊗[K]
          KRightMod K Λ₂ (ch₂.term p.1.2.1 (Nat.lt_succ_iff.mp p.1.2.2)))) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  dsimp only
  let fs₁ := flatExactSeqOfExactResolutionChain ch₁
  let fs₂ := flatExactSeqOfExactResolutionChain ch₂
  let _ := fs₁.1.hGrp; let _ := fs₁.1.hMod; let _ := fs₁.1.hFin
  let _ := fs₂.1.hGrp; let _ := fs₂.1.hMod; let _ := fs₂.1.hFin
  have ht : (tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).termPack r hr =
      (tensorExactResolutionChainK K Λ₁ Λ₂ ch₁ ch₂).termPack r hr := by
    unfold tensorExactResolutionChain; exact exactResolutionChainCongr_termPack _ _ r hr
  have hpack : (tensorExactResolutionChainK K Λ₁ Λ₂ ch₁ ch₂).termPack r hr =
      ⟨doubleTotTerm K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r,
        doubleTotGrp K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r,
        doubleTotMod K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r,
        doubleTotFin K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r⟩ := by
    unfold tensorExactResolutionChainK tensorExactResolutionChainKWithPack
    exact tensorFlatExactSeqWithPack_termPack K Λ₁ Λ₂ fs₁.1 fs₂.1 r hr
  have htot := ht.trans hpack
  let Target := ∀ p : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = r},
    KRightMod K Λ₁ (ch₁.term p.1.1.1 (Nat.lt_succ_iff.mp p.1.1.2)) ⊗[K]
      KRightMod K Λ₂ (ch₂.term p.1.2.1 (Nat.lt_succ_iff.mp p.1.2.2))
  let P : ∀ (X : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X]
      [Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X], Prop :=
    fun X _ _ _ ↦ Nonempty (X ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] Target)
  let eIdx : {p : Fin (r + 1) // p.1 ≤ a ∧ r - p.1 ≤ b} ≃
      {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = r} :=
    { toFun := fun p ↦
        ⟨(⟨p.1.1, Nat.lt_succ_of_le p.2.1⟩, ⟨r - p.1.1, Nat.lt_succ_of_le p.2.2⟩),
          Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.2)⟩
      invFun := fun q ↦
        ⟨⟨q.1.1.1, by have := q.2; omega⟩,
          ⟨Nat.lt_succ_iff.mp q.1.1.2, by
            change r - q.1.1.1 ≤ b; have := q.2; have := Nat.lt_succ_iff.mp q.1.2.2; omega⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext (Fin.ext rfl)
        (Fin.ext (by change r - q.1.1.1 = q.1.2.1; have := q.2; omega))) }
  have hsub : ∀ p : Fin (r + 1), ¬ (p.1 ≤ a ∧ r - p.1 ≤ b) →
      Subsingleton
        (KRightMod K Λ₁ (fs₁.1.term p.1) ⊗[K] KRightMod K Λ₂ (fs₂.1.term (r - p.1))) := by
    intro p hp
    by_cases hpa : p.1 ≤ a
    · have hqb : b < r - p.1 := by omega
      have _ : Subsingleton (fs₂.1.term (r - p.1)) := fs₂.1.sub_gt (r - p.1) hqb
      have _ : Subsingleton (KRightMod K Λ₂ (fs₂.1.term (r - p.1))) :=
        ⟨fun u v ↦ congr_arg KRightMod.ofOrig (Subsingleton.elim u.toOrig v.toOrig)⟩
      exact subsingleton_tensorRight_right K _ _
    · have _ : Subsingleton (fs₁.1.term p.1) := fs₁.1.sub_gt p.1 (not_le.mp hpa)
      have _ : Subsingleton (KRightMod K Λ₁ (fs₁.1.term p.1)) :=
        ⟨fun u v ↦ congr_arg KRightMod.ofOrig (Subsingleton.elim u.toOrig v.toOrig)⟩
      exact subsingleton_tensorRight_left K _ _
  let eTerm : ∀ q : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = r},
      (KRightMod K Λ₁ (fs₁.1.term (eIdx.symm q).1.1) ⊗[K]
        KRightMod K Λ₂ (fs₂.1.term (r - (eIdx.symm q).1.1))) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (KRightMod K Λ₁ (ch₁.term q.1.1.1 (Nat.lt_succ_iff.mp q.1.1.2)) ⊗[K]
        KRightMod K Λ₂ (ch₂.term q.1.2.1 (Nat.lt_succ_iff.mp q.1.2.2))) := fun q ↦
    tensorTermEquivCongr Λ₁ Λ₂
      (fs₁.2 q.1.1.1 (Nat.lt_succ_iff.mp q.1.1.2)).symm
      ((fs_termPack_eq_of_eq fs₂.1 (show r - (eIdx.symm q).1.1 = q.1.2.1 by
        have := q.2; change r - q.1.1.1 = q.1.2.1; omega)).trans
        (fs₂.2 q.1.2.1 (Nat.lt_succ_iff.mp q.1.2.2)).symm)
  have hgoal : @P (doubleTotTerm K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r)
      (doubleTotGrp K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r)
      (doubleTotMod K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r)
      (doubleTotFin K Λ₁ Λ₂ fs₁.1.term fs₂.1.term r) :=
    ⟨piLinearEquivOfSubsingleton
      (fun p : Fin (r + 1) ↦
        KRightMod K Λ₁ (fs₁.1.term p.1) ⊗[K] KRightMod K Λ₂ (fs₂.1.term (r - p.1)))
      (fun q : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = r} ↦
        KRightMod K Λ₁ (ch₁.term q.1.1.1 (Nat.lt_succ_iff.mp q.1.1.2)) ⊗[K]
          KRightMod K Λ₂ (ch₂.term q.1.2.1 (Nat.lt_succ_iff.mp q.1.2.2)))
      (fun p : Fin (r + 1) ↦ p.1 ≤ a ∧ r - p.1 ≤ b) hsub eIdx eTerm⟩
  exact termPack_congr_tensor P htot.symm hgoal

/-- The degree-`0` term of `tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂` is
`(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-linearly equivalent to
`KRightMod K Λ₁ (ch₁.term 0 _) ⊗[K] KRightMod K Λ₂ (ch₂.term 0 _)`. -/
public theorem tensorExactResolutionChain_term_zero_linearEquiv (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ}
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    Nonempty ((tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).term 0 (Nat.zero_le _) ≃ₗ[
      (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (KRightMod K Λ₁ (ch₁.term 0 (Nat.zero_le _)) ⊗[K]
        KRightMod K Λ₂ (ch₂.term 0 (Nat.zero_le _)))) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  obtain ⟨e⟩ := tensorExactResolutionChain_term_linearEquiv K Λ₁ Λ₂ ch₁ ch₂ 0 (Nat.zero_le _)
  let p₀ : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = 0} :=
    ⟨(⟨0, Nat.zero_lt_succ a⟩, ⟨0, Nat.zero_lt_succ b⟩), rfl⟩
  have hp₀ : ∀ p : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = 0}, p = p₀ := fun p ↦
    Subtype.ext (Prod.ext (Fin.ext (by have := p.2; omega)) (Fin.ext (by have := p.2; omega)))
  exact ⟨e.trans (piUniqueLinearEquiv _ p₀ hp₀)⟩

/-- The top degree-`(a + b)` term of `tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂` is
`(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-linearly equivalent to
`KRightMod K Λ₁ (ch₁.term a le_rfl) ⊗[K] KRightMod K Λ₂ (ch₂.term b le_rfl)`. -/
public theorem tensorExactResolutionChain_term_top_linearEquiv (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {a b : ℕ}
    {M : Type u} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type u} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (ch₁ : ExactResolutionChain Λ₁ M a) (ch₂ : ExactResolutionChain Λ₂ N b) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    Nonempty ((tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂).term (a + b) le_rfl ≃ₗ[
      (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      (KRightMod K Λ₁ (ch₁.term a le_rfl) ⊗[K]
        KRightMod K Λ₂ (ch₂.term b le_rfl))) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  obtain ⟨e⟩ := tensorExactResolutionChain_term_linearEquiv K Λ₁ Λ₂ ch₁ ch₂ (a + b) le_rfl
  let pTop : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = a + b} :=
    ⟨(⟨a, Nat.lt_succ_self a⟩, ⟨b, Nat.lt_succ_self b⟩), rfl⟩
  have hpTop : ∀ p : {p : Fin (a + 1) × Fin (b + 1) // p.1.1 + p.2.1 = a + b}, p = pTop :=
    fun p ↦ by
      have ha : p.1.1.1 ≤ a := Nat.lt_succ_iff.mp p.1.1.2
      have hb : p.1.2.1 ≤ b := Nat.lt_succ_iff.mp p.1.2.2
      have hs := p.2
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  exact ⟨e.trans (piUniqueLinearEquiv _ pTop hpTop)⟩

end TensorChain
end Papers.arxiv_2406_00253
