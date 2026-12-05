module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v1,
   https://arxiv.org/abs/2409.00390v1, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.Basic
public import Papers.arxiv_2409_00390.Coalgebras
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Duality for Nearly Coassociative, `L`-, and `R`-Coalgebras

Formalization of the second half of Section 5 of E. Barreiro, S. Benayadi, and C. Rizzo,
*Bialgebra theory for nearly associative algebras and $LR$-algebras: Equivalence,
characterization, and $LR$-Yang-Baxter equation* (`arXiv:2409.00390v1`), under standard Lean
axioms.

## Main declarations

- Finite-free duality (Proposition 5.3): `isNearlyCoassociative_iff_isNearlyAssociative_dualAlg`,
  `isLCoalgebra_iff_isLAlgebra_dualAlg`, `isRCoalgebra_iff_isRAlgebra_dualAlg`,
  `isLRCoalgebra_iff_isLRAlgebra_dualAlg`, `isNALCoalgebra_iff_isNALAlgebra_dualAlg`,
  `dualComulAlg`, `dualComul`, `dualCoalgebra_duality_equivalences`,
  `isNearlyCoassociative_dualComulAlg_mul_iff`, `isLCoalgebra_dualComulAlg_mul_iff`,
  `isRCoalgebra_dualComulAlg_mul_iff`, `isLRCoalgebra_dualComulAlg_mul_iff`,
  `isNALCoalgebra_dualComulAlg_mul_iff`.
- Erratum disproofs: `UnrepairedNearlyCoassoc`, `erratum_unrepaired_pro_duality_false`,
  `erratum_unrepaired_pro_duality_converse_false`, `erratum_unrepaired_cor_l_implies_r_false`.
- Examples 5.7–5.8: `nilpotentFourComul`, `isNALCoalgebra_nilpotentFourComul`,
  `oneTensorSixComul`, `oneTensorSixComul_isNALCoalgebra_and_ne_zero`.

## Source correspondence

`main.tex` (Section 5, `1309–1394`): dual coalgebra construction
(`1309–1334`), Prop 5.3 (`1335`), Cor 5.4 (`1353`), Exs 5.7–5.8 (`1373, 1384`).

## Formalization Notes

- **Definition 5.1, Proposition 5.3(1), Corollary 5.4 (`main.tex`, lines 1255, 1340, 1353)**: prints
  `(Δ ⊗ I) Δ = ξ (I ⊗ Δ) Δ` with `ξ(x ⊗ y ⊗ z) = y ⊗ z ⊗ x` instead of `ξ⁻¹(x ⊗ y ⊗ z) = z ⊗ x ⊗ y`
  (`TensorProduct.cyclicPermRight`). Both directions of un-repaired Proposition 5.3(1) and
  un-repaired Corollary 5.4 are disproved on `SixDimNearlyAssoc` and a `4`-dim `ℚ`-coalgebra.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Triple pairing helpers -/

section TriplePair
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

private def triplePair (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h))

@[simp] private lemma triplePair_tmul (f g h : Module.Dual R A) (x y z : A) :
    triplePair f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl

private lemma triplePair_lTensor (Δ : A →ₗ[R] A ⊗[R] A) (f g h : Module.Dual R A) (x : A) :
    triplePair f g h (Δ.lTensor A (Δ x)) = dualMul Δ f (dualMul Δ g h) x := by
  have heq : triplePair f g h ∘ₗ Δ.lTensor A =
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] dualMul Δ g h) := TensorProduct.ext' fun a b ↦ by
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.dualDistrib_apply,
      dualMul_apply]
    exact (Δ b).inductionOn (fun _ _ ↦ rfl) fun _ _ hu hv ↦ by
      simp only [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
  rw [dualMul_apply]
  exact LinearMap.congr_fun heq (Δ x)

private lemma triplePair_assoc_rTensor (Δ : A →ₗ[R] A ⊗[R] A) (f g h : Module.Dual R A) (x : A) :
    triplePair f g h ((TensorProduct.assoc R A A A) (Δ.rTensor A (Δ x))) =
      dualMul Δ (dualMul Δ f g) h x := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A =
      TensorProduct.dualDistrib R A A (dualMul Δ f g ⊗ₜ[R] h) := TensorProduct.ext' fun a b ↦ by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.dualDistrib_apply, dualMul_apply]
    exact (Δ a).inductionOn (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hu hv ↦ by
      simp only [TensorProduct.add_tmul, map_add, add_mul, hu, hv]
  rw [dualMul_apply]
  exact LinearMap.congr_fun heq (Δ x)

private lemma triplePair_cyclicPermRight (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h (TensorProduct.cyclicPermRight R A t) = triplePair g h f t := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.cyclicPermRight R A).toLinearMap =
      triplePair g h f := TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_left_comm, mul_comm]
  exact LinearMap.congr_fun heq t

private lemma triplePair_cyclicPermRight_symm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h ((TensorProduct.cyclicPermRight R A).symm t) = triplePair h f g t := by
  have h1 := triplePair_cyclicPermRight h f g ((TensorProduct.cyclicPermRight R A).symm t)
  rwa [LinearEquiv.apply_symm_apply, eq_comm] at h1

private lemma triplePair_leftComm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h (TensorProduct.leftComm R A A A t) = triplePair g f h t := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.leftComm R A A A).toLinearMap =
      triplePair g f h := TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_left_comm]
  exact LinearMap.congr_fun heq t

private lemma triplePair_lTensor_comm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h ((TensorProduct.comm R A A).toLinearMap.lTensor A t) =
      triplePair f h g t := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.comm R A A).toLinearMap.lTensor A =
      triplePair f h g := TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_comm]
  exact LinearMap.congr_fun heq t
end TriplePair

/-! ### 2. Finite-free duality equivalences (Proposition 5.3) -/

section FiniteFreeDuality
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [Module.Free R A] [Module.Finite R A]

private lemma eq_of_dualDistrib_tmul_eq {t₁ t₂ : A ⊗[R] A}
    (h : ∀ f g : Module.Dual R A,
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t₁ =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t₂) : t₁ = t₂ := by
  let e := (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R A)).trans
    (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A))
  refine e.injective (LinearMap.ext fun w ↦ w.inductionOn (fun f g ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : A ⊗[R] A) : e t (f ⊗ₜ[R] g) = TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t :=
    t.inductionOn (fun _ _ ↦ by simp [e, mul_comm]) fun _ _ hu hv ↦ by simp [map_add, hu, hv]
  rw [hev, hev, h f g]

private lemma eq_of_triplePair_eq {t₁ t₂ : A ⊗[R] (A ⊗[R] A)}
    (h : ∀ f g k : Module.Dual R A, triplePair f g k t₁ = triplePair f g k t₂) : t₁ = t₂ := by
  let e₃ := (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R (A ⊗[R] A))).trans
    (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R (A ⊗[R] A)))
  refine e₃.injective (LinearMap.ext fun w ↦ w.inductionOn (fun f ψ ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hψ : TensorProduct.dualDistrib R A A ((TensorProduct.dualDistribEquiv R A A).symm ψ) = ψ :=
    by rw [← TensorProduct.toLinearMap_dualDistribEquiv]; exact LinearEquiv.apply_symm_apply _ ψ
  rw [← hψ]
  refine ((TensorProduct.dualDistribEquiv R A A).symm ψ).inductionOn (fun g k ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  have hev (t : A ⊗[R] (A ⊗[R] A)) :
      e₃ t (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] k)) = triplePair f g k t :=
    t.inductionOn
      (fun _ yz ↦ yz.inductionOn (fun _ _ ↦ by simp [e₃, mul_comm]) fun _ _ hu hv ↦ by
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply] at hu hv ⊢; rw [hu, hv])
      fun _ _ hu hv ↦ by simp [map_add, hu, hv]
  rw [hev, hev, h f g k]

/-- Proposition 5.3(1): over a finitely generated free `R`-module `A`, `(A, Δ)` is nearly
coassociative if and only if `DualAlg Δ` is nearly associative. -/
theorem isNearlyCoassociative_iff_isNearlyAssociative_dualAlg (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyCoassociative Δ ↔ IsNearlyAssociative (DualAlg Δ) := by
  refine ⟨fun h ↦ h.isNearlyAssociative_dualAlg, fun h ↦ ?_⟩
  rw [isNearlyCoassociative_iff]; ext x; refine eq_of_triplePair_eq fun f g k ↦ ?_
  have hx := LinearMap.congr_fun (congrArg DualAlg.ofDualAlg
    (h.nearly_assoc (DualAlg.toDualAlg Δ f) (DualAlg.toDualAlg Δ g) (DualAlg.toDualAlg Δ k))) x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DualAlg.ofDualAlg_mul,
    DualAlg.ofDualAlg_toDualAlg, triplePair_assoc_rTensor, triplePair_cyclicPermRight,
    triplePair_lTensor] using hx

/-- Proposition 5.3(2): over a finitely generated free `R`-module `A`, `(A, Δ)` is an
`L`-coalgebra if and only if `DualAlg Δ` is an `L`-algebra. -/
theorem isLCoalgebra_iff_isLAlgebra_dualAlg (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLCoalgebra Δ ↔ IsLAlgebra (DualAlg Δ) := by
  refine ⟨fun h ↦ h.isLAlgebra_dualAlg, fun h ↦ ?_⟩
  rw [isLCoalgebra_iff]; ext x; refine eq_of_triplePair_eq fun f g k ↦ ?_
  have hx := LinearMap.congr_fun (congrArg DualAlg.ofDualAlg
    (h.left_comm_mul (DualAlg.toDualAlg Δ f) (DualAlg.toDualAlg Δ g) (DualAlg.toDualAlg Δ k))) x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DualAlg.ofDualAlg_mul,
    DualAlg.ofDualAlg_toDualAlg, triplePair_lTensor, triplePair_leftComm] using hx

/-- Proposition 5.3(3): over a finitely generated free `R`-module `A`, `(A, Δ)` is an
`R`-coalgebra if and only if `DualAlg Δ` is an `R`-algebra. -/
theorem isRCoalgebra_iff_isRAlgebra_dualAlg (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRCoalgebra Δ ↔ IsRAlgebra (DualAlg Δ) := by
  refine ⟨fun h ↦ h.isRAlgebra_dualAlg, fun h ↦ ?_⟩
  rw [isRCoalgebra_iff]; ext x; refine eq_of_triplePair_eq fun f g k ↦ ?_
  have hx := LinearMap.congr_fun (congrArg DualAlg.ofDualAlg
    (h.right_comm_mul (DualAlg.toDualAlg Δ f) (DualAlg.toDualAlg Δ g) (DualAlg.toDualAlg Δ k))) x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DualAlg.ofDualAlg_mul,
    DualAlg.ofDualAlg_toDualAlg, triplePair_assoc_rTensor, triplePair_lTensor_comm] using hx

theorem isLRCoalgebra_iff_isLRAlgebra_dualAlg (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLRCoalgebra Δ ↔ IsLRAlgebra (DualAlg Δ) := by
  rw [isLRCoalgebra_iff, NearlyAssociative.isLRAlgebra_iff, isLCoalgebra_iff_isLAlgebra_dualAlg,
    isRCoalgebra_iff_isRAlgebra_dualAlg]

theorem isNALCoalgebra_iff_isNALAlgebra_dualAlg (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNALCoalgebra Δ ↔ IsNALAlgebra (DualAlg Δ) := by
  rw [isNALCoalgebra_iff, isNALAlgebra_iff,
    isNearlyCoassociative_iff_isNearlyAssociative_dualAlg, isLCoalgebra_iff_isLAlgebra_dualAlg]

/-- Dualize an `R`-bilinear multiplication `op : A →ₗ[R] A →ₗ[R] A` on a finitely generated free
`R`-module `A` to a comultiplication `Δ_{A*}` on `Module.Dual R A` (`main.tex`, line 1325). -/
noncomputable def dualComulAlg (op : A →ₗ[R] A →ₗ[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A ⊗[R] Module.Dual R A :=
  (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ (TensorProduct.lift op).dualMap
theorem dualComulAlg_def (op : A →ₗ[R] A →ₗ[R] A) :
    dualComulAlg op = (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ
      (TensorProduct.lift op).dualMap := by rfl

@[simp, grind =] theorem dualDistrib_dualComulAlg (op : A →ₗ[R] A →ₗ[R] A)
    (f : Module.Dual R A) (x y : A) :
    TensorProduct.dualDistrib R A A (dualComulAlg op f) (x ⊗ₜ[R] y) = f (op x y) := by
  rw [dualComulAlg_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]; rfl

@[simp] private lemma dualMul_dualComulAlg_eval (op : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    dualMul (dualComulAlg op) (Module.Dual.eval R A x) (Module.Dual.eval R A y) =
      Module.Dual.eval R A (op x y) := by
  ext f
  have hpair (t : Module.Dual R A ⊗[R] Module.Dual R A) :
      TensorProduct.dualDistrib R (Module.Dual R A) (Module.Dual R A)
          ((Module.Dual.eval R A x) ⊗ₜ[R] (Module.Dual.eval R A y)) t =
        TensorProduct.dualDistrib R A A t (x ⊗ₜ[R] y) :=
    t.inductionOn (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
  rw [dualMul_apply, hpair, dualDistrib_dualComulAlg]; rfl

private lemma equiv_law3_iff {X Y : Type*} (e : X ≃ Y)
    (P : X → X → X → Prop) (Q : Y → Y → Y → Prop)
    (hPQ : ∀ x y z : X, Q (e x) (e y) (e z) ↔ P x y z) :
    (∀ f g k : Y, Q f g k) ↔ (∀ x y z : X, P x y z) := by
  refine ⟨fun h x y z ↦ (hPQ x y z).mp (h (e x) (e y) (e z)), fun h f g k ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective f; obtain ⟨y, rfl⟩ := e.surjective g
  obtain ⟨z, rfl⟩ := e.surjective k; exact (hPQ x y z).mpr (h x y z)

private noncomputable def evalDualAlgEquiv (op : A →ₗ[R] A →ₗ[R] A) :
    A ≃ DualAlg (dualComulAlg op) :=
  (Module.evalEquiv R A).toEquiv.trans (DualAlg.toDualAlg (dualComulAlg op))
private lemma evalDualAlgEquiv_mul (op : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    evalDualAlgEquiv op x * evalDualAlgEquiv op y = evalDualAlgEquiv op (op x y) :=
  DualAlg.ext (by simp [evalDualAlgEquiv])

/-- Dualize a multiplication `op` on `Module.Dual R A` to a comultiplication `Δ : A →ₗ[R] A ⊗[R] A`
via `Module.evalEquiv R A` (`eq: product A^*=coproduct A`, line 1309). -/
noncomputable def dualComul
    (op : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) : A →ₗ[R] A ⊗[R] A :=
  (TensorProduct.congr (Module.evalEquiv R A).symm (Module.evalEquiv R A).symm).toLinearMap ∘ₗ
    dualComulAlg op ∘ₗ (Module.evalEquiv R A).toLinearMap
theorem dualComul_def (op : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    dualComul op = (TensorProduct.congr (Module.evalEquiv R A).symm
      (Module.evalEquiv R A).symm).toLinearMap ∘ₗ dualComulAlg op ∘ₗ
        (Module.evalEquiv R A).toLinearMap := by rfl

@[simp, grind =] theorem dualDistrib_dualComul
    (op : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (f g : Module.Dual R A) (x : A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (dualComul op x) = op f g x := by
  have hpair (t : Module.Dual R (Module.Dual R A) ⊗[R] Module.Dual R (Module.Dual R A)) :
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)
          (TensorProduct.congr (Module.evalEquiv R A).symm (Module.evalEquiv R A).symm t) =
        TensorProduct.dualDistrib R (Module.Dual R A) (Module.Dual R A) t (f ⊗ₜ[R] g) :=
    t.inductionOn (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
  rw [dualComul_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    hpair, dualDistrib_dualComulAlg]; rfl

@[simp, grind =] theorem dualMul_dualComul
    (op : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    dualMul (dualComul op) = op := by ext f g x; simp

@[simp, grind =] theorem dualComul_dualMul (Δ : A →ₗ[R] A ⊗[R] A) :
    dualComul (dualMul Δ) = Δ := by ext x; exact eq_of_dualDistrib_tmul_eq fun f g ↦ by simp
end FiniteFreeDuality

section AlgebraDualCoalgebra
/-- Proposition 5.3 (`pro:  nearly coasso coalg and L-coalg`, combined finite-dimensional form):
threefold duality equivalence between `(A, Δ)` and `DualAlg Δ`. -/
theorem dualCoalgebra_duality_equivalences {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (Δ : A →ₗ[K] A ⊗[K] A) :
    (IsNearlyCoassociative Δ ↔ IsNearlyAssociative (DualAlg Δ)) ∧
      (IsLCoalgebra Δ ↔ IsLAlgebra (DualAlg Δ)) ∧ (IsRCoalgebra Δ ↔ IsRAlgebra (DualAlg Δ)) :=
  ⟨isNearlyCoassociative_iff_isNearlyAssociative_dualAlg Δ,
   isLCoalgebra_iff_isLAlgebra_dualAlg Δ, isRCoalgebra_iff_isRAlgebra_dualAlg Δ⟩

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [Module.Free R A] [Module.Finite R A] [IsScalarTower R A A] [SMulCommClass R A A]

theorem isNearlyCoassociative_dualComulAlg_mul_iff :
    IsNearlyCoassociative (dualComulAlg (LinearMap.mul R A)) ↔ IsNearlyAssociative A := by
  rw [isNearlyCoassociative_iff_isNearlyAssociative_dualAlg,
    NearlyAssociative.isNearlyAssociative_iff, NearlyAssociative.isNearlyAssociative_iff]
  exact equiv_law3_iff (evalDualAlgEquiv (LinearMap.mul R A)) _ _ fun _ _ _ ↦ by
    simp only [evalDualAlgEquiv_mul, (evalDualAlgEquiv _).injective.eq_iff, LinearMap.mul_apply']

theorem isLCoalgebra_dualComulAlg_mul_iff :
    IsLCoalgebra (dualComulAlg (LinearMap.mul R A)) ↔ IsLAlgebra A := by
  rw [isLCoalgebra_iff_isLAlgebra_dualAlg, NearlyAssociative.isLAlgebra_iff,
    NearlyAssociative.isLAlgebra_iff]
  exact equiv_law3_iff (evalDualAlgEquiv (LinearMap.mul R A)) _ _ fun _ _ _ ↦ by
    simp only [evalDualAlgEquiv_mul, (evalDualAlgEquiv _).injective.eq_iff, LinearMap.mul_apply']

theorem isRCoalgebra_dualComulAlg_mul_iff :
    IsRCoalgebra (dualComulAlg (LinearMap.mul R A)) ↔ IsRAlgebra A := by
  rw [isRCoalgebra_iff_isRAlgebra_dualAlg, NearlyAssociative.isRAlgebra_iff,
    NearlyAssociative.isRAlgebra_iff]
  exact equiv_law3_iff (evalDualAlgEquiv (LinearMap.mul R A)) _ _ fun _ _ _ ↦ by
    simp only [evalDualAlgEquiv_mul, (evalDualAlgEquiv _).injective.eq_iff, LinearMap.mul_apply']

theorem isLRCoalgebra_dualComulAlg_mul_iff :
    IsLRCoalgebra (dualComulAlg (LinearMap.mul R A)) ↔ IsLRAlgebra A := by
  rw [isLRCoalgebra_iff, NearlyAssociative.isLRAlgebra_iff, isLCoalgebra_dualComulAlg_mul_iff,
    isRCoalgebra_dualComulAlg_mul_iff]

theorem isNALCoalgebra_dualComulAlg_mul_iff :
    IsNALCoalgebra (dualComulAlg (LinearMap.mul R A)) ↔ IsNALAlgebra A := by
  rw [isNALCoalgebra_iff, isNALAlgebra_iff, isNearlyCoassociative_dualComulAlg_mul_iff,
    isLCoalgebra_dualComulAlg_mul_iff]
end AlgebraDualCoalgebra

/-! ### 3. Section 5 Erratum Disproofs (`ξ` vs `ξ⁻¹`) -/

/-- Un-repaired equation from `main.tex` line 1255 using
`ξ = (TensorProduct.cyclicPermRight K A).symm` instead of `ξ⁻¹`. -/
def UnrepairedNearlyCoassoc {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
    (Δ : A →ₗ[K] A ⊗[K] A) : Prop :=
  (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
    (TensorProduct.cyclicPermRight K A).symm.toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ
theorem unrepairedNearlyCoassoc_def {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
    (Δ : A →ₗ[K] A ⊗[K] A) :
    UnrepairedNearlyCoassoc Δ = ((TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      (TensorProduct.cyclicPermRight K A).symm.toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ) := by rfl
@[simp, grind =] theorem unrepairedNearlyCoassoc_iff {K A : Type*} [CommSemiring K]
    [AddCommMonoid A] [Module K A] (Δ : A →ₗ[K] A ⊗[K] A) :
    UnrepairedNearlyCoassoc Δ ↔ (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      (TensorProduct.cyclicPermRight K A).symm.toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ := by rfl

private noncomputable def sixDimLinearEquiv : SixDimNearlyAssoc ≃ₗ[ℚ] (Fin 6 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

scoped instance instModuleFiniteSixDimNearlyAssoc : Module.Finite ℚ SixDimNearlyAssoc :=
  Module.Finite.equiv sixDimLinearEquiv.symm

/-- Disproof of un-repaired Proposition 5.3(1) (`main.tex`, line 1340, forward direction): on
`SixDimNearlyAssoc`, `Δ := dualComulAlg (LinearMap.mul ℚ SixDimNearlyAssoc)` has nearly
associative dual algebra `DualAlg Δ` yet fails `UnrepairedNearlyCoassoc Δ`. -/
theorem erratum_unrepaired_pro_duality_false :
    let Δ := dualComulAlg (LinearMap.mul ℚ SixDimNearlyAssoc)
    IsNearlyAssociative (DualAlg Δ) ∧ ¬ UnrepairedNearlyCoassoc Δ := by
  intro Δ
  have hna : IsNearlyCoassociative Δ :=
    isNearlyCoassociative_dualComulAlg_mul_iff.mpr inferInstance
  refine ⟨hna.isNearlyAssociative_dualAlg, fun hunrep ↦ ?_⟩
  have hlaw : ∀ a b c : SixDimNearlyAssoc, a * b * c = c * (a * b) := fun a b c ↦ by
    apply (Module.evalEquiv ℚ SixDimNearlyAssoc).injective
    ext f
    have hx := congrArg (triplePair (Module.evalEquiv ℚ SixDimNearlyAssoc a)
      (Module.evalEquiv ℚ SixDimNearlyAssoc b) (Module.evalEquiv ℚ SixDimNearlyAssoc c))
      (LinearMap.congr_fun ((unrepairedNearlyCoassoc_iff Δ).mp hunrep) f)
    simpa only [Δ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, triplePair_assoc_rTensor,
      triplePair_cyclicPermRight_symm, triplePair_lTensor, Module.evalEquiv_apply,
      dualMul_dualComulAlg_eval, Module.Dual.eval_apply, LinearMap.mul_apply'] using hx
  obtain ⟨x, y, z, hne⟩ := SixDimNearlyAssoc.separation.2.2.2.2
  apply hne
  rw [associator_apply, sub_eq_zero]
  calc x * y * z = y * (z * x) := IsNearlyAssociative.nearly_assoc x y z
    _ = z * x * y := (hlaw z x y).symm
    _ = x * (y * z) := IsNearlyAssociative.nearly_assoc z x y

/-- Disproof of un-repaired Proposition 5.3(1) (`main.tex`, line 1340, converse direction):
the `4`-dimensional `ℚ`-coalgebra `(C, Δ)` satisfies `UnrepairedNearlyCoassoc Δ`, yet `DualAlg Δ`
is not nearly associative. -/
theorem erratum_unrepaired_pro_duality_converse_false :
    ∃ (C : Type) (_ : AddCommGroup C) (_ : Module ℚ C) (_ : Module.Finite ℚ C)
      (Δ : C →ₗ[ℚ] C ⊗[ℚ] C),
      UnrepairedNearlyCoassoc Δ ∧ ¬ IsNearlyAssociative (DualAlg Δ) := by
  let e : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i 1
  let Δ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) ⊗[ℚ] (Fin 4 → ℚ) :=
    (LinearMap.proj (2 : Fin 4)).smulRight (e 0 ⊗ₜ[ℚ] e 1) +
      (LinearMap.proj (3 : Fin 4)).smulRight (e 0 ⊗ₜ[ℚ] e 2 + e 2 ⊗ₜ[ℚ] e 0)
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, inferInstance, Δ, ?_, fun hna ↦ ?_⟩
  · rw [unrepairedNearlyCoassoc_iff]; ext x; simp [Δ, e]
  · have hl : IsLCoalgebra Δ := by rw [isLCoalgebra_iff]; ext x; simp [Δ, e]
    have hl_alg : IsLAlgebra (DualAlg Δ) := (isLCoalgebra_iff_isLAlgebra_dualAlg Δ).mp hl
    have hr_alg : IsRAlgebra (DualAlg Δ) := (isRAlgebra_iff_isLAlgebra (DualAlg Δ)).mpr hl_alg
    have hr : IsRCoalgebra Δ := (isRCoalgebra_iff_isRAlgebra_dualAlg Δ).mpr hr_alg
    let p₀ : Module.Dual ℚ (Fin 4 → ℚ) := LinearMap.proj (0 : Fin 4)
    let p₁ : Module.Dual ℚ (Fin 4 → ℚ) := LinearMap.proj (1 : Fin 4)
    have h1 := congrArg (triplePair p₀ p₁ p₀)
      (LinearMap.congr_fun ((isRCoalgebra_iff Δ).mp hr) (e 3))
    simp [Δ, e, p₀, p₁] at h1

/-- Disproof of un-repaired Corollary 5.4 (`main.tex`, line 1353): under `UnrepairedNearlyCoassoc`,
`IsLCoalgebra Δ` does not imply `IsRCoalgebra Δ`. -/
theorem erratum_unrepaired_cor_l_implies_r_false :
    ∃ (C : Type) (_ : AddCommGroup C) (_ : Module ℚ C) (_ : Module.Finite ℚ C)
      (Δ : C →ₗ[ℚ] C ⊗[ℚ] C),
      UnrepairedNearlyCoassoc Δ ∧ IsLCoalgebra Δ ∧ ¬ IsRCoalgebra Δ := by
  let e : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i 1
  let Δ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) ⊗[ℚ] (Fin 4 → ℚ) :=
    (LinearMap.proj (2 : Fin 4)).smulRight (e 0 ⊗ₜ[ℚ] e 1) +
      (LinearMap.proj (3 : Fin 4)).smulRight (e 0 ⊗ₜ[ℚ] e 2 + e 2 ⊗ₜ[ℚ] e 0)
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, inferInstance, Δ, ?_, ?_, fun hr ↦ ?_⟩
  · rw [unrepairedNearlyCoassoc_iff]; ext x; simp [Δ, e]
  · rw [isLCoalgebra_iff]; ext x; simp [Δ, e]
  · let p₀ : Module.Dual ℚ (Fin 4 → ℚ) := LinearMap.proj (0 : Fin 4)
    let p₁ : Module.Dual ℚ (Fin 4 → ℚ) := LinearMap.proj (1 : Fin 4)
    have h1 := congrArg (triplePair p₀ p₁ p₀)
      (LinearMap.congr_fun (isRCoalgebra_iff Δ |>.mp hr) (e 3))
    simp [Δ, e, p₀, p₁] at h1

/-! ### 4. Examples 5.7 and 5.8 -/

/-- Example 5.7 (`ex: nearly coassociative L-coalgebra asso`, line 1373): `4`-dimensional
comultiplication on `Fin 4 → ℚ` with `Δ(e₀) = 2 (e₃ ⊗ e₃)` and
`Δ(e₁) = e₃ ⊗ e₂ - e₂ ⊗ e₃ + 2 (e₃ ⊗ e₃)`. -/
def nilpotentFourComul : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) ⊗[ℚ] (Fin 4 → ℚ) :=
  let e : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i 1
  (LinearMap.proj (0 : Fin 4)).smulRight ((2 : ℚ) • (e 3 ⊗ₜ[ℚ] e 3)) +
    (LinearMap.proj (1 : Fin 4)).smulRight
      (e 3 ⊗ₜ[ℚ] e 2 - e 2 ⊗ₜ[ℚ] e 3 + (2 : ℚ) • (e 3 ⊗ₜ[ℚ] e 3))
theorem nilpotentFourComul_def :
    nilpotentFourComul =
      let e : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i 1
      (LinearMap.proj (0 : Fin 4)).smulRight ((2 : ℚ) • (e 3 ⊗ₜ[ℚ] e 3)) +
        (LinearMap.proj (1 : Fin 4)).smulRight
          (e 3 ⊗ₜ[ℚ] e 2 - e 2 ⊗ₜ[ℚ] e 3 + (2 : ℚ) • (e 3 ⊗ₜ[ℚ] e 3)) := by rfl
@[simp, grind =] theorem nilpotentFourComul_apply (x : Fin 4 → ℚ) :
    nilpotentFourComul x =
      x 0 • ((2 : ℚ) • (Pi.single (3 : Fin 4) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 3 1)) +
        x 1 • (Pi.single (3 : Fin 4) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 2 1 -
          Pi.single (2 : Fin 4) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 3 1 +
          (2 : ℚ) • (Pi.single (3 : Fin 4) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 3 1)) := by rfl
theorem nilpotentFourComul_ne_zero : nilpotentFourComul ≠ 0 := fun h0 ↦ by
  let p₃ : Module.Dual ℚ (Fin 4 → ℚ) := LinearMap.proj (3 : Fin 4)
  have h1 := congrArg (TensorProduct.dualDistrib ℚ (Fin 4 → ℚ) (Fin 4 → ℚ) (p₃ ⊗ₜ[ℚ] p₃))
    (LinearMap.congr_fun h0 (Pi.single 0 1))
  simp [p₃] at h1
/-- Example 5.7: `nilpotentFourComul` is a nearly coassociative `L`-coalgebra (`NAL`-coalgebra). -/
theorem isNALCoalgebra_nilpotentFourComul : IsNALCoalgebra nilpotentFourComul := by
  have hr : nilpotentFourComul.rTensor (Fin 4 → ℚ) ∘ₗ nilpotentFourComul = 0 := by ext x; simp
  have hl : nilpotentFourComul.lTensor (Fin 4 → ℚ) ∘ₗ nilpotentFourComul = 0 := by ext x; simp
  rw [isNALCoalgebra_iff]
  exact ⟨by rw [isNearlyCoassociative_iff, hr, hl, LinearMap.comp_zero, LinearMap.comp_zero],
    by rw [isLCoalgebra_iff, hl, LinearMap.comp_zero]⟩

/-- Example 5.8 (`ex: nearly coassociative L-coalgebra not asso`, line 1384): `6`-dimensional
comultiplication on `Fin 6 → ℚ` with `Δ(e₀) = e₅ ⊗ e₅` and `Δ(eᵢ) = 0` for `i ≠ 0`. -/
def oneTensorSixComul : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) ⊗[ℚ] (Fin 6 → ℚ) :=
  (LinearMap.proj (0 : Fin 6)).smulRight (Pi.single (5 : Fin 6) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 5 1)
theorem oneTensorSixComul_def :
    oneTensorSixComul = (LinearMap.proj (0 : Fin 6)).smulRight
      (Pi.single (5 : Fin 6) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 5 1) := by rfl
@[simp, grind =] theorem oneTensorSixComul_apply (x : Fin 6 → ℚ) :
    oneTensorSixComul x = x 0 • (Pi.single (5 : Fin 6) (1 : ℚ) ⊗ₜ[ℚ] Pi.single 5 1) := by rfl
/-- Example 5.8: `oneTensorSixComul` is a non-zero `NAL`-coalgebra. -/
theorem oneTensorSixComul_isNALCoalgebra_and_ne_zero :
    IsNALCoalgebra oneTensorSixComul ∧ oneTensorSixComul ≠ 0 := by
  have hr : oneTensorSixComul.rTensor (Fin 6 → ℚ) ∘ₗ oneTensorSixComul = 0 := by ext x; simp
  have hl : oneTensorSixComul.lTensor (Fin 6 → ℚ) ∘ₗ oneTensorSixComul = 0 := by ext x; simp
  refine ⟨(isNALCoalgebra_iff _).mpr ⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · rw [isNearlyCoassociative_iff, hr, hl, LinearMap.comp_zero, LinearMap.comp_zero]
  · rw [isLCoalgebra_iff, hl, LinearMap.comp_zero]
  · let p₅ : Module.Dual ℚ (Fin 6 → ℚ) := LinearMap.proj (5 : Fin 6)
    have h1 := congrArg (TensorProduct.dualDistrib ℚ (Fin 6 → ℚ) (Fin 6 → ℚ) (p₅ ⊗ₜ[ℚ] p₅))
      (LinearMap.congr_fun h0 (Pi.single 0 1))
    simp [p₅] at h1
end Papers.arxiv_2409_00390
end
