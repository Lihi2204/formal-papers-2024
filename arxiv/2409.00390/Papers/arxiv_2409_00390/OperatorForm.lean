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

public import Papers.arxiv_2409_00390.CoboundaryBialgebras
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Operator `R`-Form of `LRYBE` and Coboundary Nearly Associative Bialgebras

Formalization of Section 7 (Part 2: the associated linear operator `rTensorToLinear`, Remark 7.18,
Proposition 7.19, Remark 7.20, and Proposition 7.21) of E. Barreiro, S. Benayadi, and C. Rizzo
(`arXiv:2409.00390v1`, `main.tex` lines `2055–2323`) under standard
Lean axioms.

## Main declarations

- `rTensorToLinear`, `rTensorToLinear_skew`, `rTensorToLinear_skew_iff`,
  `rTensorToLinear_skew_iff_neg_comm` (`eq: R`, `rmk: r skew-symmetric R`).
- `isLRYBESolution_iff_rTensorToLinear`, `isLRYBESolution_iff_rTensorToLinear_of_skew`
  (Proposition 7.19 & Remark 7.20, `main.tex:2069, 2106`).
- `isNearlyAssociativeBialgebra_coboundaryComul_iff_rTensorToLinear`,
  `coboundary_rTensorToLinear_characterization` (Proposition 7.21, `main.tex:2121`).

## Formalization Notes

- **Proposition 7.21 (`main.tex:2121–2151`)**: Conditions `(1)`, `(2)`, `(4)` in the printed
  statement contain typos (`L_x^*` for `R_x^*` in `(1)`, unrepaired `ξ` vs `ξ⁻¹` sign in `(2)`,
  `-` for `+` in `(4)`). Both `isNearlyAssociativeBialgebra_coboundaryComul_iff_rTensorToLinear`
  and `coboundary_rTensorToLinear_characterization` state and prove the repaired equivalences.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Tensor-to-operator map `rTensorToLinear` and skew-symmetry -/

section RTensorToLinear

section Semiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Canonical `R`-linear operator `R_r : Module.Dual R A →ₗ[R] A` associated to `r : A ⊗[R] A`,
sending `f` to `TensorProduct.lid R A (f.rTensor A r)` (`eq: R`, `main.tex:2058`). -/
def rTensorToLinear (r : A ⊗[R] A) : Module.Dual R A →ₗ[R] A where
  toFun f := TensorProduct.lid R A (f.rTensor A r)
  map_add' _ _ := by simp [LinearMap.rTensor_add]
  map_smul' _ _ := by simp [LinearMap.rTensor_smul]

/-- Definitional formula for `rTensorToLinear`. -/
theorem rTensorToLinear_def (r : A ⊗[R] A) (f : Module.Dual R A) :
    rTensorToLinear r f = TensorProduct.lid R A (f.rTensor A r) := by rfl

@[simp, grind =] theorem rTensorToLinear_tmul (a b : A) (f : Module.Dual R A) :
    rTensorToLinear (a ⊗ₜ[R] b) f = f a • b := by rfl

@[simp, grind =] theorem rTensorToLinear_zero : rTensorToLinear (0 : A ⊗[R] A) = 0 := by
  ext f; simp [rTensorToLinear_def]

@[simp, grind =] theorem rTensorToLinear_add (r s : A ⊗[R] A) :
    rTensorToLinear (r + s) = rTensorToLinear r + rTensorToLinear s := by
  ext f; simp [rTensorToLinear_def]

@[simp, grind =] theorem rTensorToLinear_smul (c : R) (r : A ⊗[R] A) :
    rTensorToLinear (c • r) = c • rTensorToLinear r := by
  ext f; simp [rTensorToLinear_def]

private lemma dual_rTensorToLinear_eq (r : A ⊗[R] A) (f g : Module.Dual R A) :
    f (rTensorToLinear r g) = TensorProduct.dualDistrib R A A (g ⊗ₜ[R] f) r :=
  r.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])

private lemma dual_rTensorToLinear_comm (r : A ⊗[R] A) (f g : Module.Dual R A) :
    f (rTensorToLinear (TensorProduct.comm R A A r) g) = g (rTensorToLinear r f) := by
  rw [dual_rTensorToLinear_eq, dual_rTensorToLinear_eq]
  exact r.inductionOn (fun _ _ ↦ by simp [mul_comm]) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[simp, grind =] theorem rTensorToLinear_neg (r : A ⊗[R] A) :
    rTensorToLinear (-r) = -rTensorToLinear r := by
  ext f; simp [rTensorToLinear_def]

@[simp, grind =] theorem rTensorToLinear_sub (r s : A ⊗[R] A) :
    rTensorToLinear (r - s) = rTensorToLinear r - rTensorToLinear s := by
  ext f; simp [rTensorToLinear_def]

/-- For a skew-symmetric tensor `r : A ⊗[R] A` (`r + τ r = 0`), the operator
`rTensorToLinear r` satisfies `f (rTensorToLinear r g) = -g (rTensorToLinear r f)`. -/
theorem rTensorToLinear_skew {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0)
    (f g : Module.Dual R A) : f (rTensorToLinear r g) = -g (rTensorToLinear r f) := by
  rw [← dual_rTensorToLinear_comm r g f, eq_neg_of_add_eq_zero_right hr, rTensorToLinear_neg,
    LinearMap.neg_apply, map_neg]

private lemma eq_of_dualDistrib_tmul_eq [Module.Free R A] [Module.Finite R A] {t₁ t₂ : A ⊗[R] A}
    (h : ∀ f g : Module.Dual R A, TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t₁ =
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t₂) : t₁ = t₂ := by
  let e : A ⊗[R] A ≃ₗ[R] Module.Dual R (Module.Dual R A ⊗[R] Module.Dual R A) :=
    (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R A)).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A))
  apply e.injective; apply LinearMap.ext; intro w
  refine w.inductionOn (fun f g ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : A ⊗[R] A) : e t (f ⊗ₜ[R] g) = TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t :=
    t.inductionOn (fun _ _ ↦ by simp [e, mul_comm]) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h f g]

private lemma eq_zero_iff_forall_dualDistrib [Module.Free R A] [Module.Finite R A]
    (t : A ⊗[R] A) : t = 0 ↔ ∀ f₁ f₂ : Module.Dual R A,
      TensorProduct.dualDistrib R A A (f₁ ⊗ₜ[R] f₂) t = 0 :=
  ⟨fun h _ _ ↦ by rw [h, map_zero],
    fun h ↦ eq_of_dualDistrib_tmul_eq fun f₁ f₂ ↦ by rw [h f₁ f₂, map_zero]⟩

/-- Over a finite free `R`-module `A`, a tensor `r : A ⊗[R] A` is skew-symmetric iff
`f (rTensorToLinear r g) = -g (rTensorToLinear r f)` for all `f, g : Module.Dual R A`. -/
theorem rTensorToLinear_skew_iff [Module.Free R A] [Module.Finite R A] (r : A ⊗[R] A) :
    r + TensorProduct.comm R A A r = 0 ↔
      ∀ f g : Module.Dual R A, f (rTensorToLinear r g) = -g (rTensorToLinear r f) := by
  refine ⟨fun hr ↦ rTensorToLinear_skew hr, fun h ↦ eq_of_dualDistrib_tmul_eq fun g f ↦ ?_⟩
  rw [map_add, map_zero, ← dual_rTensorToLinear_eq,
    ← dual_rTensorToLinear_eq (r := TensorProduct.comm R A A r), dual_rTensorToLinear_comm,
    h f g, neg_add_cancel]

/-- **Remark 7.18** (`rmk: r skew-symmetric R`, `main.tex:2063`): `r` is skew-symmetric iff
`rTensorToLinear r f = -rTensorToLinear (TensorProduct.comm R A A r) f` for all `f`. -/
theorem rTensorToLinear_skew_iff_neg_comm [Module.Free R A] [Module.Finite R A] (r : A ⊗[R] A) :
    r + TensorProduct.comm R A A r = 0 ↔
      ∀ f : Module.Dual R A,
        rTensorToLinear r f = -rTensorToLinear (TensorProduct.comm R A A r) f := by
  refine ⟨fun hr f ↦ ?_, fun h ↦ ?_⟩
  · have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
    rw [hcomm, rTensorToLinear_neg, LinearMap.neg_apply, neg_neg]
  · rw [rTensorToLinear_skew_iff]
    intro f g
    rw [h g, map_neg, dual_rTensorToLinear_comm]

end Ring

end RTensorToLinear

/-! ### 2. Operator `R`-form of `LRYBE` and coboundary bialgebras -/

section TriplePairHelpers

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private def triplePair (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h))

@[simp] private lemma triplePair_tmul (f g h : Module.Dual R A) (x y z : A) :
    triplePair f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl

private lemma triplePair_rTensor (f g h : Module.Dual R A) (φ : A →ₗ[R] A)
    (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h (φ.rTensor (A ⊗[R] A) t) = triplePair (f ∘ₗ φ) g h t :=
  LinearMap.congr_fun (show triplePair f g h ∘ₗ φ.rTensor (A ⊗[R] A) = triplePair (f ∘ₗ φ) g h
    from TensorProduct.ext_threefold' fun _ _ _ ↦ rfl) t

private lemma triplePair_leftComm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h (TensorProduct.leftComm R A A A t) = triplePair g f h t :=
  LinearMap.congr_fun (show triplePair f g h ∘ₗ (TensorProduct.leftComm R A A A).toLinearMap =
    triplePair g f h from TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_left_comm]) t

private lemma eq_zero_of_triplePair [Module.Free R A] [Module.Finite R A]
    {t : A ⊗[R] (A ⊗[R] A)} (h : ∀ f g k : Module.Dual R A, triplePair f g k t = 0) : t = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff R t]; intro Φ
  obtain ⟨u, rfl⟩ := (TensorProduct.dualDistribEquiv R A (A ⊗[R] A)).surjective Φ
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv]
  induction u with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul f ψ =>
    obtain ⟨w, rfl⟩ := (TensorProduct.dualDistribEquiv R A A).surjective ψ
    rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv]
    induction w with
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, h₁, h₂,
      add_zero]
    | tmul g k => exact h f g k

private lemma eq_zero_iff_forall_triplePair [Module.Free R A] [Module.Finite R A]
    (t : A ⊗[R] (A ⊗[R] A)) :
    t = 0 ↔ ∀ f₁ f₂ f₃ : Module.Dual R A, triplePair f₁ f₂ f₃ t = 0 :=
  ⟨fun h _ _ _ ↦ by rw [h, map_zero], eq_zero_of_triplePair⟩

private lemma dualDistrib_comp_lTensor (f g : Module.Dual R A) (φ : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (φ.lTensor A t) =
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ φ)) t :=
  LinearMap.congr_fun (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ φ.lTensor A =
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ φ)) from TensorProduct.ext' fun _ _ ↦ by simp) t

private lemma dualDistrib_comp_rTensor (f g : Module.Dual R A) (φ : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (φ.rTensor A t) =
      TensorProduct.dualDistrib R A A ((f ∘ₗ φ) ⊗ₜ[R] g) t :=
  LinearMap.congr_fun (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ φ.rTensor A =
    TensorProduct.dualDistrib R A A ((f ∘ₗ φ) ⊗ₜ[R] g) from TensorProduct.ext' fun _ _ ↦ by simp) t

private lemma dualDistrib_comm (f g : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (TensorProduct.comm R A A t) =
      TensorProduct.dualDistrib R A A (g ⊗ₜ[R] f) t :=
  LinearMap.congr_fun (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ
    (TensorProduct.comm R A A).toLinearMap = TensorProduct.dualDistrib R A A (g ⊗ₜ[R] f) from
      TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]) t

private lemma dualDistrib_map (f g : Module.Dual R A) (φ ψ : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (TensorProduct.map φ ψ t) =
      TensorProduct.dualDistrib R A A ((f ∘ₗ φ) ⊗ₜ[R] (g ∘ₗ ψ)) t :=
  LinearMap.congr_fun (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ TensorProduct.map φ ψ =
    TensorProduct.dualDistrib R A A ((f ∘ₗ φ) ⊗ₜ[R] (g ∘ₗ ψ)) from
      TensorProduct.ext' fun _ _ ↦ by simp) t

private lemma triplePair_assoc_rTensor_eq (Δ : A →ₗ[R] A ⊗[R] A)
    (f₁ f₂ f₃ : Module.Dual R A) (x : A) :
    triplePair f₁ f₂ f₃ (TensorProduct.assoc R A A A (Δ.rTensor A (Δ x))) =
      TensorProduct.dualDistrib R A A (f₁ ⊗ₜ[R] f₂) (Δ (dualLeftAct Δ f₃ x)) := by
  rw [dualLeftAct_apply]
  refine LinearMap.congr_fun (show triplePair f₁ f₂ f₃ ∘ₗ (TensorProduct.assoc R A A A).toLinearMap
    ∘ₗ Δ.rTensor A = TensorProduct.dualDistrib R A A (f₁ ⊗ₜ[R] f₂) ∘ₗ Δ ∘ₗ
    (TensorProduct.rid R A).toLinearMap ∘ₗ f₃.lTensor A from TensorProduct.ext' fun a b ↦ ?_) (Δ x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
  refine (Δ a).inductionOn (fun u v ↦ by simp only [TensorProduct.assoc_tmul, triplePair_tmul,
    TensorProduct.dualDistrib_apply, smul_eq_mul]; ring) (fun u v hu hv ↦ by
      simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv])

private lemma triplePair_cyclicPermRight_lTensor_eq (Δ : A →ₗ[R] A ⊗[R] A)
    (f₁ f₂ f₃ : Module.Dual R A) (x : A) :
    triplePair f₁ f₂ f₃ (TensorProduct.cyclicPermRight R A (Δ.lTensor A (Δ x))) =
      TensorProduct.dualDistrib R A A (f₃ ⊗ₜ[R] f₁) (Δ (dualRightAct Δ f₂ x)) := by
  rw [dualRightAct_apply]
  refine LinearMap.congr_fun (show triplePair f₁ f₂ f₃ ∘ₗ
    (TensorProduct.cyclicPermRight R A).toLinearMap ∘ₗ Δ.lTensor A = TensorProduct.dualDistrib R A A
    (f₃ ⊗ₜ[R] f₁) ∘ₗ Δ ∘ₗ (TensorProduct.lid R A).toLinearMap ∘ₗ f₂.rTensor A from
    TensorProduct.ext' fun a b ↦ ?_) (Δ x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
  refine (Δ b).inductionOn (fun u v ↦ by simp only [TensorProduct.cyclicPermRight_tmul,
    triplePair_tmul, TensorProduct.dualDistrib_apply, smul_eq_mul]; ring) (fun u v hu hv ↦ by
      simp only [TensorProduct.tmul_add, map_add, smul_add, hu, hv])

end TriplePairHelpers

section OperatorForm

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma dualLeftMap_mul_flip_eq (x : A) (f : Module.Dual R A) :
    dualLeftMap (LinearMap.mul R A).flip x f = f ∘ₗ LinearMap.mulRight R x := by ext z; simp

private lemma dualRightMap_mul_eq (x : A) (f : Module.Dual R A) :
    dualRightMap (LinearMap.mul R A) x f = f ∘ₗ LinearMap.mulLeft R x := by ext z; simp

private lemma triplePair_leg12Mul23 (f g h : Module.Dual R A) (r s : A ⊗[R] A) :
    triplePair f g h (leg12Mul23 R A r s) =
      g (rTensorToLinear r f * rTensorToLinear (TensorProduct.comm R A A s) h) := by
  induction r with
  | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, rTensorToLinear_add, add_mul, hu, hv]
  | tmul a b => induction s with
    | add _ _ hu hv =>
      simp only [map_add, rTensorToLinear_add, LinearMap.add_apply, mul_add, hu, hv]
    | tmul c d => simp only [leg12Mul23_tmul, triplePair_tmul, TensorProduct.comm_tmul,
      rTensorToLinear_tmul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; ring

private lemma triplePair_leg13Mul12 (f g h : Module.Dual R A) (r s : A ⊗[R] A) :
    triplePair f g h (leg13Mul12 R A r s) = f (rTensorToLinear (TensorProduct.comm R A A r) h *
      rTensorToLinear (TensorProduct.comm R A A s) g) := by
  induction r with
  | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, rTensorToLinear_add, add_mul, hu, hv]
  | tmul a b => induction s with
    | add _ _ hu hv =>
      simp only [map_add, rTensorToLinear_add, LinearMap.add_apply, mul_add, hu, hv]
    | tmul c d => simp only [leg13Mul12_tmul, triplePair_tmul, TensorProduct.comm_tmul,
      rTensorToLinear_tmul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; ring

private lemma triplePair_leg23Mul13 (f g h : Module.Dual R A) (r s : A ⊗[R] A) :
    triplePair f g h (leg23Mul13 R A r s) = h (rTensorToLinear r g * rTensorToLinear s f) := by
  induction r with
  | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, rTensorToLinear_add, add_mul, hu, hv]
  | tmul a b => induction s with
    | add _ _ hu hv =>
      simp only [map_add, rTensorToLinear_add, LinearMap.add_apply, mul_add, hu, hv]
    | tmul c d => simp only [leg23Mul13_tmul, triplePair_tmul, rTensorToLinear_tmul,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]

private lemma triplePair_lrYBETensor {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0)
    (f g h : Module.Dual R A) : triplePair f g h (lrYBETensor R A r) =
      -(f (rTensorToLinear r h * rTensorToLinear r g) + g (rTensorToLinear r f *
        rTensorToLinear r h) + h (rTensorToLinear r g * rTensorToLinear r f)) := by
  have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
  rw [lrYBETensor_def, map_sub, map_sub, triplePair_leg12Mul23, triplePair_leg13Mul12,
    triplePair_leg23Mul13, hcomm]
  simp only [rTensorToLinear_neg, LinearMap.neg_apply, mul_neg, neg_mul, neg_neg, map_neg]; abel

/-- **Proposition 7.19** (`main.tex:2069`): over a finite free `R`-module `A`, a tensor
`r : A ⊗[R] A` is a skew-symmetric solution of the `LRYBE` iff `R = rTensorToLinear r` satisfies
`f (R g) = -g (R f)` and `f (R h * R g) + g (R f * R h) + h (R g * R f) = 0` for all
`f, g, h : Module.Dual R A`. -/
theorem isLRYBESolution_iff_rTensorToLinear [Module.Free R A] [Module.Finite R A]
    (r : A ⊗[R] A) :
    (r + TensorProduct.comm R A A r = 0 ∧ IsLRYBESolution R A r) ↔
      (∀ f g : Module.Dual R A, f (rTensorToLinear r g) = -g (rTensorToLinear r f)) ∧
      (∀ f g h : Module.Dual R A,
        f (rTensorToLinear r h * rTensorToLinear r g) +
          g (rTensorToLinear r f * rTensorToLinear r h) +
          h (rTensorToLinear r g * rTensorToLinear r f) = 0) := by
  refine ⟨fun ⟨hr, hsol⟩ ↦ ⟨(rTensorToLinear_skew_iff r).mp hr, fun f g h ↦ ?_⟩,
    fun ⟨hskew, hcyc⟩ ↦ ?_⟩
  · have ht := congrArg (triplePair f g h) ((isLRYBESolution_iff R A r).mp hsol)
    rwa [triplePair_lrYBETensor hr, map_zero, neg_eq_zero] at ht
  · have hr : r + TensorProduct.comm R A A r = 0 := (rTensorToLinear_skew_iff r).mpr hskew
    refine ⟨hr, (isLRYBESolution_iff R A r).mpr (eq_zero_of_triplePair fun f g h ↦ ?_)⟩
    rw [triplePair_lrYBETensor hr, hcyc f g h, neg_zero]

/-- **Proposition 7.19 & Remark 7.20** (`main.tex:2069, 2106`): operator `R`-form of the `LRYBE`
assuming skew-symmetry `hr : r + TensorProduct.comm R A A r = 0`. -/
theorem isLRYBESolution_iff_rTensorToLinear_of_skew [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsLRYBESolution R A r ↔
      ∀ f g h : Module.Dual R A,
        f (rTensorToLinear r h * rTensorToLinear r g) +
          g (rTensorToLinear r f * rTensorToLinear r h) +
          h (rTensorToLinear r g * rTensorToLinear r f) = 0 :=
  ⟨fun hsol ↦ ((isLRYBESolution_iff_rTensorToLinear r).mp ⟨hr, hsol⟩).2,
   fun hcyc ↦ ((isLRYBESolution_iff_rTensorToLinear r).mpr
     ⟨(rTensorToLinear_skew_iff r).mp hr, hcyc⟩).2⟩

private lemma dualDistrib_coboundaryComul_of_skew {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (u v : Module.Dual R A) (z : A) :
    TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (coboundaryComul r z) =
      -u (z * rTensorToLinear r v) - v (rTensorToLinear r u * z) := by
  rw [coboundaryComul_apply, map_sub, dualDistrib_comp_rTensor, dualDistrib_comp_lTensor,
    ← dual_rTensorToLinear_eq r v (u ∘ₗ LinearMap.mulLeft R z),
    ← dual_rTensorToLinear_eq r (v ∘ₗ LinearMap.mulRight R z) u, rTensorToLinear_skew hr]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

private lemma dualLeftAct_coboundaryComul_of_skew {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (f : Module.Dual R A) (x : A) :
    dualLeftAct (coboundaryComul r) f x = -(x * rTensorToLinear r f -
      rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x f)) := by
  have h1 : ∀ s : A ⊗[R] A, TensorProduct.rid R A (f.lTensor A s) = rTensorToLinear
      (TensorProduct.comm R A A s) f := fun s ↦ s.inductionOn (fun _ _ ↦ rfl) (fun _ _ a b ↦ by
    simp [map_add, a, b])
  have h2 : ∀ s : A ⊗[R] A, rTensorToLinear (TensorProduct.comm R A A
      ((LinearMap.mulLeft R x).rTensor A s)) f = x * rTensorToLinear (TensorProduct.comm R A A s)
      f := fun s ↦ s.inductionOn (fun _ _ ↦ by simp [mul_smul_comm]) (fun _ _ a b ↦ by
    simp [map_add, mul_add, a, b])
  have h3 : ∀ s : A ⊗[R] A, rTensorToLinear (TensorProduct.comm R A A
      ((LinearMap.mulRight R x).lTensor A s)) f = rTensorToLinear (TensorProduct.comm R A A s)
      (dualLeftMap (LinearMap.mul R A).flip x f) := fun s ↦ s.inductionOn (fun _ _ ↦ by simp)
    (fun _ _ a b ↦ by simp [map_add, a, b])
  rw [dualLeftAct_apply, coboundaryComul_apply, map_sub, map_sub, h1, h1, h2, h3,
    eq_neg_of_add_eq_zero_right hr]; simp only [rTensorToLinear_neg, LinearMap.neg_apply, mul_neg]
  abel

private lemma dualRightAct_coboundaryComul_of_skew (r : A ⊗[R] A) (f : Module.Dual R A) (x : A) :
    dualRightAct (coboundaryComul r) f x =
      -(rTensorToLinear r f * x - rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f)) := by
  have h2 : ∀ s : A ⊗[R] A, rTensorToLinear ((LinearMap.mulLeft R x).rTensor A s) f =
      rTensorToLinear s (dualRightMap (LinearMap.mul R A) x f) := fun s ↦ s.inductionOn
    (fun _ _ ↦ by simp) (fun _ _ a b ↦ by simp [map_add, a, b])
  have h3 : ∀ s : A ⊗[R] A, rTensorToLinear ((LinearMap.mulRight R x).lTensor A s) f =
      rTensorToLinear s f * x := fun s ↦ s.inductionOn (fun _ _ ↦ by simp [smul_mul_assoc])
    (fun _ _ a b ↦ by simp [map_add, add_mul, a, b])
  rw [dualRightAct_apply, coboundaryComul_apply, map_sub, map_sub]
  change rTensorToLinear ((LinearMap.mulLeft R x).rTensor A r) f -
      rTensorToLinear ((LinearMap.mulRight R x).lTensor A r) f = _; rw [h2, h3]; abel

/-- **Operator `R`-form of the coboundary nearly associative bialgebra characterization**:
when `A` is a finite free `NAL`-algebra over `R` with `2` invertible and `r` is skew-symmetric,
`(A, *, coboundaryComul r)` is a nearly associative bialgebra iff the six dual operator conditions
in terms of `rTensorToLinear r` hold. -/
theorem isNearlyAssociativeBialgebra_coboundaryComul_iff_rTensorToLinear [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsNearlyAssociativeBialgebra (coboundaryComul r) ↔
      (∀ (x : A) (f₁ f₂ f₃ : Module.Dual R A),
        (f₁ (rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₂) * rTensorToLinear r f₃) +
          dualRightMap (LinearMap.mul R A) x f₂ (rTensorToLinear r f₃ * rTensorToLinear r f₁) +
          f₃ (rTensorToLinear r f₁ *
            rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₂))) -
        (f₂ (rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₁) * rTensorToLinear r f₃) +
          dualRightMap (LinearMap.mul R A) x f₁ (rTensorToLinear r f₃ * rTensorToLinear r f₂) +
          f₃ (rTensorToLinear r f₂ *
            rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₁))) = 0) ∧
      (∀ (x : A) (f₁ f₂ f₃ : Module.Dual R A),
        f₁ ((x * rTensorToLinear r f₃ - rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip
          x f₃)) * rTensorToLinear r f₂) + f₂ (rTensorToLinear r f₁ * (x * rTensorToLinear r f₃ -
          rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x f₃))) -
          f₃ ((rTensorToLinear r f₂ * x - rTensorToLinear r (dualRightMap (LinearMap.mul R A) x
            f₂)) * rTensorToLinear r f₁) - f₁ (rTensorToLinear r f₃ * (rTensorToLinear r f₂ * x -
          rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₂))) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        dualLeftMap (LinearMap.mul R A).flip y f₂ (rTensorToLinear r (dualRightMap
          (LinearMap.mul R A) x f₁)) - dualRightMap (LinearMap.mul R A) y f₂
          (rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x f₁)) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        f₁ (rTensorToLinear r (dualAdLinear R y (dualLeftMap (LinearMap.mul R A).flip x f₂))) +
          f₂ (rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x (dualAdLinear R y f₁))) =
            0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        dualRightMap (LinearMap.mul R A) x f₂ (rTensorToLinear r (dualRightMap (LinearMap.mul R A)
          y f₁)) - dualLeftMap (LinearMap.mul R A).flip x f₂ (rTensorToLinear r (dualLeftMap
          (LinearMap.mul R A).flip y f₁)) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        f₁ (rTensorToLinear r (dualAdLinear R (x * y) f₂)) -
          f₂ (rTensorToLinear r (dualAdLinear R (x * y) f₁)) = 0) := by
  rw [isNearlyAssociativeBialgebra_coboundaryComul_iff_nearlyCoassoc hr]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · refine forall_congr' fun x ↦ (eq_zero_iff_forall_triplePair _).trans <|
      forall₃_congr fun f₁ f₂ f₃ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub,
      triplePair_leftComm, triplePair_rTensor]
    rw [← dualRightMap_mul_eq x f₁, ← dualRightMap_mul_eq x f₂,
      triplePair_lrYBETensor hr, triplePair_lrYBETensor hr]
    exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
  · rw [isNearlyCoassociative_iff, LinearMap.ext_iff]; refine forall_congr' fun x ↦ ?_
    rw [← sub_eq_zero, eq_zero_iff_forall_triplePair]; refine forall₃_congr fun f₁ f₂ f₃ ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub,
      triplePair_assoc_rTensor_eq, triplePair_cyclicPermRight_lTensor_eq,
      dualDistrib_coboundaryComul_of_skew hr, dualLeftAct_coboundaryComul_of_skew hr,
      dualRightAct_coboundaryComul_of_skew, map_neg, sub_mul, mul_sub]
    exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
  · refine forall₂_congr fun x y ↦ (eq_zero_iff_forall_dualDistrib _).trans <|
      forall₂_congr fun f₁ f₂ ↦ ?_
    simp only [LinearMap.sub_apply, map_sub, dualDistrib_map]
    rw [← dualRightMap_mul_eq x f₁, ← dualLeftMap_mul_flip_eq y f₂,
      ← dualLeftMap_mul_flip_eq x f₁, ← dualRightMap_mul_eq y f₂,
      ← dual_rTensorToLinear_eq, ← dual_rTensorToLinear_eq]
  · refine forall₂_congr fun x y ↦ (eq_zero_iff_forall_dualDistrib _).trans <|
      forall₂_congr fun f₁ f₂ ↦ ?_
    simp only [LinearMap.sub_apply, map_sub, dualDistrib_comp_rTensor, dualDistrib_comp_lTensor]
    have h1 : f₁ ∘ₗ adLinear R y ∘ₗ LinearMap.mulRight R x =
        -(dualLeftMap (LinearMap.mul R A).flip x (dualAdLinear R y f₁)) := by
      ext z; simp [map_sub]
    have h2 : f₂ ∘ₗ LinearMap.mulRight R x ∘ₗ adLinear R y =
        -(dualAdLinear R y (dualLeftMap (LinearMap.mul R A).flip x f₂)) := by
      ext z; simp [map_sub]
    rw [h1, h2, TensorProduct.neg_tmul, TensorProduct.tmul_neg, LinearMap.map_neg,
      LinearMap.map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
      ← dual_rTensorToLinear_eq, ← dual_rTensorToLinear_eq,
      rTensorToLinear_skew hr (dualAdLinear R y (dualLeftMap (LinearMap.mul R A).flip x f₂)) f₁,
      neg_neg]
    exact ⟨fun h ↦ by rw [← neg_zero, ← h]; abel, fun h ↦ by rw [← neg_zero, ← h]; abel⟩
  · refine forall₂_congr fun x y ↦ (eq_zero_iff_forall_dualDistrib _).trans <|
      forall₂_congr fun f₁ f₂ ↦ ?_
    simp only [LinearMap.sub_apply, map_sub, dualDistrib_map]
    rw [← dualRightMap_mul_eq y f₁, ← dualRightMap_mul_eq x f₂,
      ← dualLeftMap_mul_flip_eq y f₁, ← dualLeftMap_mul_flip_eq x f₂,
      ← dual_rTensorToLinear_eq, ← dual_rTensorToLinear_eq]
  · refine forall₂_congr fun x y ↦ (eq_zero_iff_forall_dualDistrib _).trans <|
      forall₂_congr fun f₁ f₂ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub,
      dualDistrib_comm, dualDistrib_comp_rTensor]
    have h1 : f₁ ∘ₗ adLinear R (x * y) = -dualAdLinear R (x * y) f₁ := by
      ext z; simp [map_sub]
    have h2 : f₂ ∘ₗ adLinear R (x * y) = -dualAdLinear R (x * y) f₂ := by
      ext z; simp [map_sub]
    rw [h1, h2, TensorProduct.neg_tmul, TensorProduct.neg_tmul, LinearMap.map_neg,
      LinearMap.map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
      ← dual_rTensorToLinear_eq, ← dual_rTensorToLinear_eq]
    exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩

private lemma sum_perm_fin_two {M : Type*} [AddCommGroup M] (F : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) • F σ = F 1 - F (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hfin2 (σ 0) with h0 | h0
    · left; ext i; fin_cases i
      · simp [h0]
      · have h1ne : σ 1 ≠ 0 := by simpa [h0] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rcases hfin2 (σ 1) with h1 | h1
        · exact absurd h1 h1ne
        · simp [h1]
    · right; ext i; fin_cases i
      · simp [h0]
      · have h1ne : σ 1 ≠ 1 := by simpa [h0] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rcases hfin2 (σ 1) with h1 | h1
        · simp [h1]
        · exact absurd h1 h1ne
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have h0 := congrArg (fun σ ↦ σ 0) h; simp at h0
  rw [huniv, Finset.sum_pair hne, Equiv.Perm.sign_one, Units.val_one, one_zsmul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
    neg_one_zsmul, sub_eq_add_neg]

/-- **Proposition 7.21** (`main.tex:2121`, repaired Conds `(1)` `R_x^*`, `(2)` `ξ⁻¹`, `(4)` `+`):
when `A` is a finite free `NAL`-algebra over `R` with `2` invertible and `r` is skew-symmetric,
`(A, *, coboundaryComul r)` is a nearly associative bialgebra iff the six operator conditions in
terms of `rTensorToLinear r` hold, with `S₂` alternating sums in `(1)` and `(6)`. -/
theorem coboundary_rTensorToLinear_characterization [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] [IsNALAlgebra A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsNearlyAssociativeBialgebra (coboundaryComul r) ↔
      (∀ (x : A) (f₁ f₂ f₃ : Module.Dual R A),
        let f : Fin 2 → Module.Dual R A := fun i ↦ if i = 0 then f₁ else f₂
        ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
          (f (σ 0) (rTensorToLinear r (dualRightMap (LinearMap.mul R A) x (f (σ 1))) *
              rTensorToLinear r f₃) +
            dualRightMap (LinearMap.mul R A) x (f (σ 1))
              (rTensorToLinear r f₃ * rTensorToLinear r (f (σ 0))) +
            f₃ (rTensorToLinear r (f (σ 0)) *
              rTensorToLinear r (dualRightMap (LinearMap.mul R A) x (f (σ 1))))) = 0) ∧
      (∀ (x : A) (f₁ f₂ f₃ : Module.Dual R A),
        f₁ ((x * rTensorToLinear r f₃ -
            rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x f₃)) *
          rTensorToLinear r f₂) +
        f₂ (rTensorToLinear r f₁ * (x * rTensorToLinear r f₃ -
          rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x f₃))) -
        f₃ ((rTensorToLinear r f₂ * x -
          rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₂)) *
          rTensorToLinear r f₁) -
        f₁ (rTensorToLinear r f₃ * (rTensorToLinear r f₂ * x -
          rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₂))) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        dualLeftMap (LinearMap.mul R A).flip y f₂
          (rTensorToLinear r (dualRightMap (LinearMap.mul R A) x f₁)) -
        dualRightMap (LinearMap.mul R A) y f₂
          (rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip x f₁)) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        f₁ (rTensorToLinear r
            (dualAdLinear R y (dualLeftMap (LinearMap.mul R A).flip x f₂))) +
          f₂ (rTensorToLinear r
            (dualLeftMap (LinearMap.mul R A).flip x (dualAdLinear R y f₁))) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        dualRightMap (LinearMap.mul R A) x f₂
          (rTensorToLinear r (dualRightMap (LinearMap.mul R A) y f₁)) -
        dualLeftMap (LinearMap.mul R A).flip x f₂
          (rTensorToLinear r (dualLeftMap (LinearMap.mul R A).flip y f₁)) = 0) ∧
      (∀ (x y : A) (f₁ f₂ : Module.Dual R A),
        let f : Fin 2 → Module.Dual R A := fun i ↦ if i = 0 then f₁ else f₂
        ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
          f (σ 0) (rTensorToLinear r (dualAdLinear R (x * y) (f (σ 1)))) = 0) := by
  rw [isNearlyAssociativeBialgebra_coboundaryComul_iff_rTensorToLinear hr]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))))
  · refine forall₄_congr fun x f₁ f₂ f₃ ↦ ?_
    dsimp only
    rw [sum_perm_fin_two]
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl
  · refine forall₄_congr fun x y f₁ f₂ ↦ ?_
    dsimp only
    rw [sum_perm_fin_two]
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl

end OperatorForm

end Papers.arxiv_2409_00390

end
