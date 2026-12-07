module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.CoalgebraDuality
public import Papers.arxiv_2409_00390.DrinfeldDouble

/-!
# Nearly Associative Bialgebras and Characterization Theorems

Formalization of Section 6 (Part 2: bialgebra definitions, Remark 6.3, Theorems 6.4–6.5, and the
unrepaired Theorem 6.5 counterexample) of E. Barreiro, S. Benayadi, and C. Rizzo
(`arXiv:2409.00390v2`, `main.tex` lines `1432–1576`) under standard
Lean axioms.

## Main declarations

- **Bialgebra definitions & Remark 6.3 (`main.tex:1433–1453`)**: `IsMBialgebra`,
  `IsNearlyAssociativeBialgebra`, `IsLBialgebra`, `IsRBialgebra`, `IsLRBialgebra`,
  `isNearlyAssociativeBialgebra_iff_drinfeldDouble`, `bialgebra_tfae`, `isMBialgebra_tfae`.
- **Compatibility & Theorems 6.4–6.5 (`main.tex:1456–1576`)**: `IsBialgebraCompat`,
  `isNearlyAssociativeBialgebra_iff_compat`,
  `isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat`,
  `isNearlyAssociativeBialgebra_iff`, `erratum_thm65_unrepaired_false`.

## Formalization Notes

- **Theorem 6.5 (`teo: nearly ass bialgebras comultiplication`, line `1572`)**: inherits the `ξ`
  for `ξ⁻¹` typo from Definition 5.1 (`main.tex:1255`); disproved under `UnrepairedNearlyCoassoc`
  in `erratum_thm65_unrepaired_false` and repaired via `IsNALCoalgebra`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

universe u v

/-! ### 1. Bialgebra predicates and Remark 6.3 equivalences -/

section BialgebraDefs

variable {R : Type u} {A : Type v} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Definition 6.1 (`def:bialgebras`, `main.tex:1433`): for a variety predicate `M`, `(A, *, Δ)`
is an *`M`-bialgebra* if `A`, `DualAlg Δ`, and `DrinfeldDouble R A Δ` all satisfy `M`. -/
def IsMBialgebra {K B : Type u} [CommSemiring K] [NonUnitalNonAssocSemiring B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (M : ∀ (C : Type u) [Mul C], Prop)
    (Δ : B →ₗ[K] B ⊗[K] B) : Prop :=
  M B ∧ M (DualAlg Δ) ∧ M (DrinfeldDouble K B Δ)

theorem isMBialgebra_def {K B : Type u} [CommSemiring K] [NonUnitalNonAssocSemiring B]
    [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (M : ∀ (C : Type u) [Mul C], Prop) (Δ : B →ₗ[K] B ⊗[K] B) :
    IsMBialgebra M Δ = (M B ∧ M (DualAlg Δ) ∧ M (DrinfeldDouble K B Δ)) := by rfl

@[simp, grind =] theorem isMBialgebra_iff {K B : Type u} [CommSemiring K]
    [NonUnitalNonAssocSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (M : ∀ (C : Type u) [Mul C], Prop) (Δ : B →ₗ[K] B ⊗[K] B) :
    IsMBialgebra M Δ ↔ M B ∧ M (DualAlg Δ) ∧ M (DrinfeldDouble K B Δ) := by rfl

/-- Definition 6.2 (`def: nearly associative bialgebras`, `main.tex:1444`): `(A, *, Δ)` is a
*nearly associative bialgebra* if `A`, `DualAlg Δ`, and `DrinfeldDouble R A Δ` are nearly
associative. -/
def IsNearlyAssociativeBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsNearlyAssociative A ∧ IsNearlyAssociative (DualAlg Δ) ∧
    IsNearlyAssociative (DrinfeldDouble R A Δ)

theorem isNearlyAssociativeBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ = (IsNearlyAssociative A ∧
      IsNearlyAssociative (DualAlg Δ) ∧ IsNearlyAssociative (DrinfeldDouble R A Δ)) := by rfl

@[simp, grind =] theorem isNearlyAssociativeBialgebra_iff_double (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ ↔ IsNearlyAssociative A ∧
      IsNearlyAssociative (DualAlg Δ) ∧ IsNearlyAssociative (DrinfeldDouble R A Δ) := by rfl

/-- `(A, *, Δ)` is a nearly associative bialgebra iff `DrinfeldDouble R A Δ` is nearly
associative, since `A` and `DualAlg Δ` embed as subalgebras (`main.tex:1440–1447`). -/
theorem isNearlyAssociativeBialgebra_iff_drinfeldDouble (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ ↔ IsNearlyAssociative (DrinfeldDouble R A Δ) :=
  ⟨fun h ↦ h.2.2, fun h ↦
    ⟨DrinfeldDouble.isNearlyAssociative_of_double h,
     DrinfeldDouble.isNearlyAssociative_dualAlg_of_double h, h⟩⟩

/-- `(A, *, Δ)` is an *`L`-bialgebra* if `A`, `DualAlg Δ`, and `DrinfeldDouble R A Δ` are
`L`-algebras. -/
def IsLBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsLAlgebra A ∧ IsLAlgebra (DualAlg Δ) ∧ IsLAlgebra (DrinfeldDouble R A Δ)

theorem isLBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLBialgebra Δ =
      (IsLAlgebra A ∧ IsLAlgebra (DualAlg Δ) ∧ IsLAlgebra (DrinfeldDouble R A Δ)) := by rfl

@[simp, grind =] theorem isLBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLBialgebra Δ ↔
      IsLAlgebra A ∧ IsLAlgebra (DualAlg Δ) ∧ IsLAlgebra (DrinfeldDouble R A Δ) := by rfl

/-- `(A, *, Δ)` is an *`R`-bialgebra* if `A`, `DualAlg Δ`, and `DrinfeldDouble R A Δ` are
`R`-algebras. -/
def IsRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsRAlgebra A ∧ IsRAlgebra (DualAlg Δ) ∧ IsRAlgebra (DrinfeldDouble R A Δ)

theorem isRBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRBialgebra Δ =
      (IsRAlgebra A ∧ IsRAlgebra (DualAlg Δ) ∧ IsRAlgebra (DrinfeldDouble R A Δ)) := by rfl

@[simp, grind =] theorem isRBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRBialgebra Δ ↔
      IsRAlgebra A ∧ IsRAlgebra (DualAlg Δ) ∧ IsRAlgebra (DrinfeldDouble R A Δ) := by rfl

/-- `(A, *, Δ)` is an *`LR`-bialgebra* if `A`, `DualAlg Δ`, and `DrinfeldDouble R A Δ` are
`LR`-algebras. -/
def IsLRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsLRAlgebra A ∧ IsLRAlgebra (DualAlg Δ) ∧ IsLRAlgebra (DrinfeldDouble R A Δ)

theorem isLRBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLRBialgebra Δ =
      (IsLRAlgebra A ∧ IsLRAlgebra (DualAlg Δ) ∧ IsLRAlgebra (DrinfeldDouble R A Δ)) := by rfl

@[simp, grind =] theorem isLRBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLRBialgebra Δ ↔
      IsLRAlgebra A ∧ IsLRAlgebra (DualAlg Δ) ∧ IsLRAlgebra (DrinfeldDouble R A Δ) := by rfl

theorem isMBialgebra_isNearlyAssociative_iff {K B : Type u} [CommSemiring K]
    [NonUnitalNonAssocSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (Δ : B →ₗ[K] B ⊗[K] B) :
    IsMBialgebra IsNearlyAssociative Δ ↔ IsNearlyAssociativeBialgebra Δ := by
  rw [isMBialgebra_iff, isNearlyAssociativeBialgebra_iff_double]

theorem isMBialgebra_isLAlgebra_iff {K B : Type u} [CommSemiring K]
    [NonUnitalNonAssocSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (Δ : B →ₗ[K] B ⊗[K] B) : IsMBialgebra IsLAlgebra Δ ↔ IsLBialgebra Δ := by
  rw [isMBialgebra_iff, isLBialgebra_iff]

theorem isMBialgebra_isRAlgebra_iff {K B : Type u} [CommSemiring K]
    [NonUnitalNonAssocSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (Δ : B →ₗ[K] B ⊗[K] B) : IsMBialgebra IsRAlgebra Δ ↔ IsRBialgebra Δ := by
  rw [isMBialgebra_iff, isRBialgebra_iff]

theorem isMBialgebra_isLRAlgebra_iff {K B : Type u} [CommSemiring K]
    [NonUnitalNonAssocSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (Δ : B →ₗ[K] B ⊗[K] B) : IsMBialgebra IsLRAlgebra Δ ↔ IsLRBialgebra Δ := by
  rw [isMBialgebra_iff, isLRBialgebra_iff]

/-- Compatibility equations `(6.6)–(6.7)` (`eq: 1 nearly asso bialgebra`,
`eq: 2 nearly asso bialgebra`, `main.tex:1458–1463`) for `Δ : A →ₗ[R] A ⊗[R] A`. -/
def IsBialgebraCompat (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    Δ (x * y) = (LinearMap.mulRight R y).lTensor A (Δ x) +
        TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (Δ y)) ∧
      Δ (x * y) = TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (Δ x)) +
        (LinearMap.mulLeft R x).rTensor A (Δ y) ∧
      (LinearMap.mulRight R y).rTensor A (Δ x) + (LinearMap.mulLeft R x).lTensor A (Δ y) =
        (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) ∧
      (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) =
        TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (Δ x) +
          (LinearMap.mulRight R x).rTensor A (Δ y))

theorem isBialgebraCompat_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat Δ = ∀ x y : A,
      Δ (x * y) = (LinearMap.mulRight R y).lTensor A (Δ x) +
          TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (Δ y)) ∧
        Δ (x * y) = TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (Δ x)) +
          (LinearMap.mulLeft R x).rTensor A (Δ y) ∧
        (LinearMap.mulRight R y).rTensor A (Δ x) + (LinearMap.mulLeft R x).lTensor A (Δ y) =
          (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) ∧
        (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) =
          TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (Δ x) +
            (LinearMap.mulRight R x).rTensor A (Δ y)) := by rfl

@[simp, grind =] theorem isBialgebraCompat_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat Δ ↔ ∀ x y : A,
      Δ (x * y) = (LinearMap.mulRight R y).lTensor A (Δ x) +
          TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (Δ y)) ∧
        Δ (x * y) = TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (Δ x)) +
          (LinearMap.mulLeft R x).rTensor A (Δ y) ∧
        (LinearMap.mulRight R y).rTensor A (Δ x) + (LinearMap.mulLeft R x).lTensor A (Δ y) =
          (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) ∧
        (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) =
          TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (Δ x) +
            (LinearMap.mulRight R x).rTensor A (Δ y)) := by rfl

end BialgebraDefs

section BialgebraTFAE

variable {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Module.Projective R A]

/-- Remark 6.3 (`rmk: nearly asso bial, $L$-bialg and $R$-bialg`, `main.tex:1450`): over a
projective `R`-module `A`, the four notions of nearly associative bialgebra, `L`-bialgebra,
`R`-bialgebra, and `LR`-bialgebra are pairwise equivalent. -/
theorem bialgebra_tfae (Δ : A →ₗ[R] A ⊗[R] A) :
    List.TFAE
      [IsNearlyAssociativeBialgebra Δ, IsLBialgebra Δ, IsRBialgebra Δ, IsLRBialgebra Δ] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨(isNALAlgebra_of_isNearlyAssociative_drinfeldDouble h.2.2).toIsLAlgebra,
     (isNALAlgebra_dualAlg_of_isNearlyAssociative_drinfeldDouble h.2.2).toIsLAlgebra,
     ((drinfeldDouble_r_l_na_tfae Δ).out 3 2).mp h.2.2⟩
  tfae_have 2 → 3 := fun h ↦
    ⟨(isNALAlgebra_of_isLAlgebra_drinfeldDouble h.2.2).toIsRAlgebra,
     (isNALAlgebra_dualAlg_of_isLAlgebra_drinfeldDouble h.2.2).toIsRAlgebra,
     ((drinfeldDouble_r_l_na_tfae Δ).out 2 1).mp h.2.2⟩
  tfae_have 3 → 4 := fun h ↦
    ⟨(isNALAlgebra_of_isRAlgebra_drinfeldDouble h.2.2).toIsLRAlgebra,
     (isNALAlgebra_dualAlg_of_isRAlgebra_drinfeldDouble h.2.2).toIsLRAlgebra,
     (isNALAlgebra_drinfeldDouble_of_isRAlgebra h.2.2).toIsLRAlgebra⟩
  tfae_have 4 → 1 := fun h ↦
    ⟨(isNALAlgebra_of_isLAlgebra_drinfeldDouble h.2.2.toIsLAlgebra).toIsNearlyAssociative,
     (isNALAlgebra_dualAlg_of_isLAlgebra_drinfeldDouble
       h.2.2.toIsLAlgebra).toIsNearlyAssociative,
     ((drinfeldDouble_r_l_na_tfae Δ).out 2 3).mp h.2.2.toIsLAlgebra⟩
  tfae_finish

/-- Four-way `IsMBialgebra` equivalence for `IsNearlyAssociative`, `IsLAlgebra`, `IsRAlgebra`,
and `IsLRAlgebra`. -/
theorem isMBialgebra_tfae {K B : Type u} [CommRing K] [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [Module.Projective K B]
    (Δ : B →ₗ[K] B ⊗[K] B) :
    List.TFAE
      [IsMBialgebra IsNearlyAssociative Δ, IsMBialgebra IsLAlgebra Δ,
       IsMBialgebra IsRAlgebra Δ, IsMBialgebra IsLRAlgebra Δ] := by
  simp only [isMBialgebra_isNearlyAssociative_iff, isMBialgebra_isLAlgebra_iff,
    isMBialgebra_isRAlgebra_iff, isMBialgebra_isLRAlgebra_iff]
  exact bialgebra_tfae Δ

theorem isNearlyAssociativeBialgebra_iff_isLBialgebra (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ ↔ IsLBialgebra Δ := (bialgebra_tfae Δ).out 1 2

theorem isNearlyAssociativeBialgebra_iff_isRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ ↔ IsRBialgebra Δ := (bialgebra_tfae Δ).out 1 3

theorem isNearlyAssociativeBialgebra_iff_isLRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ ↔ IsLRBialgebra Δ := (bialgebra_tfae Δ).out 1 4

theorem isLBialgebra_iff_isRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLBialgebra Δ ↔ IsRBialgebra Δ := (bialgebra_tfae Δ).out 2 3

theorem isLBialgebra_iff_isLRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLBialgebra Δ ↔ IsLRBialgebra Δ := (bialgebra_tfae Δ).out 2 4

theorem isRBialgebra_iff_isLRBialgebra (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRBialgebra Δ ↔ IsLRBialgebra Δ := (bialgebra_tfae Δ).out 3 4

end BialgebraTFAE

/-! ### 2. Theorems 6.4 and 6.5 (bialgebra characterizations and `ξ` erratum) -/

section BialgebraCharacterization

variable {R : Type u} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]

private lemma dualDistrib_comp_lTensor (f g : Module.Dual R A) (φ : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (φ.lTensor A t) =
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ φ)) t :=
  LinearMap.congr_fun
    (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ φ.lTensor A =
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ φ)) from
      TensorProduct.ext' fun _ _ ↦ by simp) t

private lemma dualDistrib_comp_rTensor (f g : Module.Dual R A) (φ : A →ₗ[R] A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (φ.rTensor A t) =
      TensorProduct.dualDistrib R A A ((f ∘ₗ φ) ⊗ₜ[R] g) t :=
  LinearMap.congr_fun
    (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ φ.rTensor A =
      TensorProduct.dualDistrib R A A ((f ∘ₗ φ) ⊗ₜ[R] g) from
      TensorProduct.ext' fun _ _ ↦ by simp) t

private lemma dualDistrib_comm (f g : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (TensorProduct.comm R A A t) =
      TensorProduct.dualDistrib R A A (g ⊗ₜ[R] f) t :=
  LinearMap.congr_fun
    (show TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ (TensorProduct.comm R A A).toLinearMap =
      TensorProduct.dualDistrib R A A (g ⊗ₜ[R] f) from
      TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]) t

private lemma eq_of_dualDistrib_tmul_eq [Module.Free R A] [Module.Finite R A] {t₁ t₂ : A ⊗[R] A}
    (h : ∀ f g : Module.Dual R A,
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t₁ =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t₂) : t₁ = t₂ := by
  let e : A ⊗[R] A ≃ₗ[R] Module.Dual R (Module.Dual R A ⊗[R] Module.Dual R A) :=
    (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R A)).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A))
  apply e.injective; apply LinearMap.ext; intro w
  refine w.inductionOn (fun f g ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : A ⊗[R] A) : e t (f ⊗ₜ[R] g) = TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) t :=
    t.inductionOn (fun _ _ ↦ by simp [e, mul_comm]) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h f g]

end BialgebraCharacterization

section CharacterizationProofs

private lemma eq_of_dual_apply_eq_ring (R : Type u) {A : Type v} [CommRing R] [AddCommGroup A]
    [Module R A] [Module.Projective R A] {x y : A} (h : ∀ f : Module.Dual R A, f x = f y) :
    x = y :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff R (x - y)).mp fun f ↦ by
    rw [map_sub, h f, sub_self])

variable {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma dualLeftMap_mul_flip_eq (x : A) (f : Module.Dual R A) :
    dualLeftMap (LinearMap.mul R A).flip x f = f ∘ₗ LinearMap.mulRight R x := by ext z; simp

private lemma dualRightMap_mul_eq (x : A) (f : Module.Dual R A) :
    dualRightMap (LinearMap.mul R A) x f = f ∘ₗ LinearMap.mulLeft R x := by ext z; simp

private lemma isRAlgebra_drinfeldDouble_iff_mixed (Δ : A →ₗ[R] A ⊗[R] A)
    [IsNALAlgebra A] [IsNALAlgebra (DualAlg Δ)] :
    IsRAlgebra (DrinfeldDouble R A Δ) ↔
      (∀ (x y : A) (f : Module.Dual R A),
        (DrinfeldDouble.inl Δ x * DrinfeldDouble.inl Δ y) *
            DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) =
          (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) *
            DrinfeldDouble.inl Δ y) ∧
      (∀ (x y : A) (f : Module.Dual R A),
        (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ x) *
            DrinfeldDouble.inl Δ y =
          (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ y) *
            DrinfeldDouble.inl Δ x) ∧
      (∀ (f g : Module.Dual R A) (x : A),
        (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) *
            DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) * DrinfeldDouble.inl Δ x =
          (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ x) *
            DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) ∧
      (∀ (x : A) (f g : Module.Dual R A),
        (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) *
            DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g) =
          (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) *
            DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) := by
  rw [NearlyAssociative.isRAlgebra_iff]
  refine ⟨fun h ↦
    ⟨fun x y f ↦ h _ _ _, fun x y f ↦ h _ _ _, fun f g x ↦ h _ _ _, fun x f g ↦ h _ _ _⟩, ?_⟩
  rintro ⟨he1, he2, he3, he4⟩ u v w
  rw [DrinfeldDouble.eq_inl_add_inr Δ u, DrinfeldDouble.eq_inl_add_inr Δ v,
    DrinfeldDouble.eq_inl_add_inr Δ w]
  set ux := (DrinfeldDouble.ofDouble u).1; set uf := (DrinfeldDouble.ofDouble u).2
  set vx := (DrinfeldDouble.ofDouble v).1; set vf := (DrinfeldDouble.ofDouble v).2
  set wx := (DrinfeldDouble.ofDouble w).1; set wf := (DrinfeldDouble.ofDouble w).2
  have hA : (DrinfeldDouble.inl Δ ux * DrinfeldDouble.inl Δ vx) * DrinfeldDouble.inl Δ wx =
      (DrinfeldDouble.inl Δ ux * DrinfeldDouble.inl Δ wx) * DrinfeldDouble.inl Δ vx := by
    simp only [← map_mul]; exact congrArg (DrinfeldDouble.inl Δ)
      (IsNALAlgebra.toIsRAlgebra.right_comm_mul ux vx wx)
  have hD : (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ uf) *
        DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ vf)) *
        DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ wf) =
      (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ uf) *
        DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ wf)) *
        DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ vf) := by
    simp only [← map_mul]; exact congrArg (DrinfeldDouble.inr Δ)
      (IsNALAlgebra.toIsRAlgebra.right_comm_mul _ _ _)
  simp only [add_mul, mul_add]
  rw [hA, hD, he1 ux vx wf, (he1 ux wx vf).symm, he2 vx wx uf,
    he3 uf vf wx, (he3 uf wf vx).symm, he4 ux vf wf]
  abel

variable [Module.Free R A] [Module.Finite R A]

private lemma double_eq_e1_iff (Δ : A →ₗ[R] A ⊗[R] A) [IsNALAlgebra A] :
    (∀ (x y : A) (f : Module.Dual R A),
      (DrinfeldDouble.inl Δ x * DrinfeldDouble.inl Δ y) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) =
        (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) *
          DrinfeldDouble.inl Δ y) ↔
    (∀ x y : A,
      Δ (x * y) = (LinearMap.mulRight R y).lTensor A (Δ x) +
        TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (Δ y))) := by
  have h1 (x y : A) (f : Module.Dual R A) :
      ((DrinfeldDouble.inl Δ x * DrinfeldDouble.inl Δ y) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) =
        (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) *
          DrinfeldDouble.inl Δ y) ↔
      dualRightAct Δ f (x * y) = dualRightAct Δ f x * y +
        dualLeftAct Δ (dualLeftMap (LinearMap.mul R A).flip x f) y := by
    rw [DrinfeldDouble.ext_iff, Prod.ext_iff]
    simp only [DrinfeldDouble.inl_apply, DrinfeldDouble.inr_apply,
      DrinfeldDouble.toDouble_mul_toDouble, DrinfeldDouble.ofDouble_toDouble,
      DualAlg.ofDualAlg_toDualAlg, mul_zero, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    exact and_iff_left (LinearMap.ext fun z ↦ by
      simp only [dualLeftMap_apply, dualRightMap_apply, LinearMap.mul_apply', LinearMap.flip_apply]
      exact congrArg f (IsNearlyAssociative.nearly_assoc y z x).symm)
  have hterm (x y : A) (f k : Module.Dual R A) :
      k (dualRightAct Δ f x * y +
          dualLeftAct Δ (dualLeftMap (LinearMap.mul R A).flip x f) y) =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] k)
          ((LinearMap.mulRight R y).lTensor A (Δ x) +
            TensorProduct.comm R A A ((LinearMap.mulRight R x).lTensor A (Δ y))) := by
    rw [map_add, dual_dualLeftAct_eq, dualMul_apply, dualLeftMap_mul_flip_eq,
      ← dualDistrib_comp_lTensor, ← dualDistrib_comm]
    have hr1 : k (dualRightAct Δ f x * y) =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] k)
          ((LinearMap.mulRight R y).lTensor A (Δ x)) := by
      change (k ∘ₗ LinearMap.mulRight R y) (dualRightAct Δ f x) = _
      rw [dual_dualRightAct_eq, dualMul_apply, dualDistrib_comp_lTensor]
    rw [hr1, ← map_add]
  refine ⟨fun h x y ↦ eq_of_dualDistrib_tmul_eq fun f k ↦ ?_,
    fun h x y f ↦ (h1 x y f).mpr (eq_of_dual_apply_eq_ring R fun k ↦ ?_)⟩
  · have hfx := congrArg k ((h1 x y f).mp (h x y f))
    rwa [dual_dualRightAct_eq, dualMul_apply, hterm] at hfx
  · have hk := congrArg (TensorProduct.dualDistrib R A A (f ⊗ₜ[R] k)) (h x y)
    rwa [← dualMul_apply, ← dual_dualRightAct_eq, ← hterm] at hk

private lemma double_eq_e2_iff (Δ : A →ₗ[R] A ⊗[R] A) [IsNALAlgebra A] :
    (∀ (x y : A) (f : Module.Dual R A),
      (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ x) *
          DrinfeldDouble.inl Δ y =
        (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ y) *
          DrinfeldDouble.inl Δ x) ↔
    (∀ x y : A,
      (LinearMap.mulRight R y).rTensor A (Δ x) + (LinearMap.mulLeft R x).lTensor A (Δ y) =
        (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y)) := by
  have h1 (x y : A) (f : Module.Dual R A) :
      ((DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ x) *
          DrinfeldDouble.inl Δ y =
        (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ y) *
          DrinfeldDouble.inl Δ x) ↔
      dualLeftAct Δ f x * y + dualLeftAct Δ (dualRightMap (LinearMap.mul R A) x f) y =
        dualLeftAct Δ f y * x + dualLeftAct Δ (dualRightMap (LinearMap.mul R A) y f) x := by
    rw [DrinfeldDouble.ext_iff, Prod.ext_iff]
    simp only [DrinfeldDouble.inl_apply, DrinfeldDouble.inr_apply,
      DrinfeldDouble.toDouble_mul_toDouble, DrinfeldDouble.ofDouble_toDouble,
      DualAlg.ofDualAlg_toDualAlg, zero_mul, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    exact and_iff_left (LinearMap.ext fun z ↦ by
      simp only [dualRightMap_apply, LinearMap.mul_apply']
      exact congrArg f (IsLAlgebra.left_comm_mul x y z))
  have hterm (x y : A) (f k : Module.Dual R A) :
      k (dualLeftAct Δ f x * y + dualLeftAct Δ (dualRightMap (LinearMap.mul R A) x f) y) =
        TensorProduct.dualDistrib R A A (k ⊗ₜ[R] f)
          ((LinearMap.mulRight R y).rTensor A (Δ x) + (LinearMap.mulLeft R x).lTensor A (Δ y)) := by
    rw [map_add, dual_dualLeftAct_eq, dualMul_apply, dualRightMap_mul_eq,
      ← dualDistrib_comp_lTensor]
    have ht1 : k (dualLeftAct Δ f x * y) =
        TensorProduct.dualDistrib R A A (k ⊗ₜ[R] f)
          ((LinearMap.mulRight R y).rTensor A (Δ x)) := by
      change (k ∘ₗ LinearMap.mulRight R y) (dualLeftAct Δ f x) = _
      rw [dual_dualLeftAct_eq, dualMul_apply, dualDistrib_comp_rTensor]
    rw [ht1, ← map_add]
  refine ⟨fun h x y ↦ eq_of_dualDistrib_tmul_eq fun k f ↦ ?_,
    fun h x y f ↦ (h1 x y f).mpr (eq_of_dual_apply_eq_ring R fun k ↦ ?_)⟩
  · have hfx := congrArg k ((h1 x y f).mp (h x y f))
    rwa [hterm x y f k, hterm y x f k, add_comm ((LinearMap.mulRight R x).rTensor A (Δ y))] at hfx
  · have hk := congrArg (TensorProduct.dualDistrib R A A (k ⊗ₜ[R] f)) (h x y)
    rwa [add_comm ((LinearMap.mulLeft R y).lTensor A (Δ x)), ← hterm x y f k,
      ← hterm y x f k] at hk

private lemma double_eq_e3_iff (Δ : A →ₗ[R] A ⊗[R] A) [IsNALAlgebra (DualAlg Δ)] :
    (∀ (f g : Module.Dual R A) (x : A),
      (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) * DrinfeldDouble.inl Δ x =
        (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ x) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) ↔
    (∀ x y : A,
      Δ (x * y) = TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (Δ x)) +
        (LinearMap.mulLeft R x).rTensor A (Δ y)) := by
  have h1 (f g : Module.Dual R A) (x : A) :
      ((DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) * DrinfeldDouble.inl Δ x =
        (DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f) * DrinfeldDouble.inl Δ x) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) ↔
      dualRightMap (LinearMap.mul R A) x (dualMul Δ f g) =
        dualMul Δ (dualRightMap (LinearMap.mul R A) x f) g +
          dualLeftMap (LinearMap.mul R A).flip (dualLeftAct Δ f x) g := by
    rw [DrinfeldDouble.ext_iff, Prod.ext_iff]
    simp only [DrinfeldDouble.inl_apply, DrinfeldDouble.inr_apply,
      DrinfeldDouble.toDouble_mul_toDouble, DrinfeldDouble.ofDouble_toDouble,
      DualAlg.ofDualAlg_toDualAlg, zero_mul, mul_zero, map_zero, LinearMap.zero_apply, zero_add,
      add_zero]
    refine and_iff_right (eq_of_dual_apply_eq_ring R fun k ↦ ?_)
    rw [dual_dualLeftAct_eq, dual_dualRightAct_eq, dual_dualLeftAct_eq]
    have hna := congrArg DualAlg.ofDualAlg (IsNearlyAssociative.nearly_assoc
      (DualAlg.toDualAlg Δ g) (DualAlg.toDualAlg Δ k) (DualAlg.toDualAlg Δ f))
    exact (LinearMap.congr_fun hna x).symm
  have hterm (x y : A) (f g : Module.Dual R A) :
      (dualMul Δ (dualRightMap (LinearMap.mul R A) x f) g +
          dualLeftMap (LinearMap.mul R A).flip (dualLeftAct Δ f x) g) y =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)
          (TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (Δ x)) +
            (LinearMap.mulLeft R x).rTensor A (Δ y)) := by
    rw [LinearMap.add_apply, dualMul_apply, dualRightMap_mul_eq, ← dualDistrib_comp_rTensor,
      dualLeftMap_apply, LinearMap.flip_apply, LinearMap.mul_apply']
    have ht2 : g (y * dualLeftAct Δ f x) =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)
          (TensorProduct.comm R A A ((LinearMap.mulLeft R y).rTensor A (Δ x))) := by
      change (g ∘ₗ LinearMap.mulLeft R y) (dualLeftAct Δ f x) = _
      rw [dual_dualLeftAct_eq, dualMul_apply, dualDistrib_comm, dualDistrib_comp_rTensor]
    rw [ht2, map_add, add_comm]
  refine ⟨fun h x y ↦ eq_of_dualDistrib_tmul_eq fun f g ↦ ?_,
    fun h f g x ↦ (h1 f g x).mpr (LinearMap.ext fun y ↦ ?_)⟩
  · have hfg := LinearMap.congr_fun ((h1 f g x).mp (h f g x)) y
    have hl : dualRightMap (LinearMap.mul R A) x (dualMul Δ f g) y =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (Δ (x * y)) := by
      rw [dualRightMap_apply, LinearMap.mul_apply', dualMul_apply]
    rwa [hl, hterm x y f g] at hfg
  · have hk := congrArg (TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)) (h x y)
    have hl : TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (Δ (x * y)) =
        dualRightMap (LinearMap.mul R A) x (dualMul Δ f g) y := by
      rw [dualRightMap_apply, LinearMap.mul_apply', dualMul_apply]
    rwa [hl, ← hterm x y f g] at hk

private lemma double_eq_e4_iff (Δ : A →ₗ[R] A ⊗[R] A) [IsNALAlgebra (DualAlg Δ)] :
    (∀ (x : A) (f g : Module.Dual R A),
      (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g) =
        (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) ↔
    (∀ x y : A,
      (LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y) =
        TensorProduct.comm R A A ((LinearMap.mulLeft R y).lTensor A (Δ x) +
          (LinearMap.mulRight R x).rTensor A (Δ y))) := by
  have h1 (x : A) (f g : Module.Dual R A) :
      ((DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g) =
        (DrinfeldDouble.inl Δ x * DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ g)) *
          DrinfeldDouble.inr Δ (DualAlg.toDualAlg Δ f)) ↔
      dualMul Δ (dualLeftMap (LinearMap.mul R A).flip x f) g +
          dualLeftMap (LinearMap.mul R A).flip (dualRightAct Δ f x) g =
        dualMul Δ (dualLeftMap (LinearMap.mul R A).flip x g) f +
          dualLeftMap (LinearMap.mul R A).flip (dualRightAct Δ g x) f := by
    rw [DrinfeldDouble.ext_iff, Prod.ext_iff]
    simp only [DrinfeldDouble.inl_apply, DrinfeldDouble.inr_apply,
      DrinfeldDouble.toDouble_mul_toDouble, DrinfeldDouble.ofDouble_toDouble,
      DualAlg.ofDualAlg_toDualAlg, mul_zero, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    refine and_iff_right (eq_of_dual_apply_eq_ring R fun k ↦ ?_)
    rw [dual_dualRightAct_eq, dual_dualRightAct_eq, dual_dualRightAct_eq, dual_dualRightAct_eq]
    have hl := congrArg DualAlg.ofDualAlg (IsLAlgebra.left_comm_mul
      (DualAlg.toDualAlg Δ f) (DualAlg.toDualAlg Δ g) (DualAlg.toDualAlg Δ k))
    exact LinearMap.congr_fun hl x
  have hterm (x y : A) (f g : Module.Dual R A) :
      (dualMul Δ (dualLeftMap (LinearMap.mul R A).flip x f) g +
          dualLeftMap (LinearMap.mul R A).flip (dualRightAct Δ f x) g) y =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)
          ((LinearMap.mulLeft R y).lTensor A (Δ x) + (LinearMap.mulRight R x).rTensor A (Δ y)) := by
    rw [LinearMap.add_apply, dualMul_apply, dualLeftMap_mul_flip_eq, ← dualDistrib_comp_rTensor,
      dualLeftMap_apply, LinearMap.flip_apply, LinearMap.mul_apply']
    have ht2 : g (y * dualRightAct Δ f x) =
        TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) ((LinearMap.mulLeft R y).lTensor A (Δ x)) := by
      change (g ∘ₗ LinearMap.mulLeft R y) (dualRightAct Δ f x) = _
      rw [dual_dualRightAct_eq, dualMul_apply, dualDistrib_comp_lTensor]
    rw [ht2, map_add, add_comm]
  refine ⟨fun h x y ↦ eq_of_dualDistrib_tmul_eq fun f g ↦ ?_,
    fun h x f g ↦ (h1 x f g).mpr (LinearMap.ext fun y ↦ ?_)⟩
  · have hfg := LinearMap.congr_fun ((h1 x f g).mp (h x f g)) y
    rwa [hterm x y f g, hterm x y g f, ← dualDistrib_comm f g] at hfg
  · have hk := congrArg (TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)) (h x y)
    rwa [dualDistrib_comm, ← hterm x y f g, ← hterm x y g f] at hk

/-- **Theorem 6.4** (`teo: characterization nearly associative bialg`, `main.tex:1456`): when `A`
and `DualAlg Δ` are `NAL`-algebras over a finitely generated free `R`-module `A`, `(A, *, Δ)` is a
nearly associative bialgebra iff `IsBialgebraCompat Δ` holds. -/
theorem isNearlyAssociativeBialgebra_iff_compat (Δ : A →ₗ[R] A ⊗[R] A)
    [IsNALAlgebra A] [IsNALAlgebra (DualAlg Δ)] :
    IsNearlyAssociativeBialgebra Δ ↔ IsBialgebraCompat Δ := by
  have hna : IsNearlyAssociative (DrinfeldDouble R A Δ) ↔ IsRAlgebra (DrinfeldDouble R A Δ) :=
    (drinfeldDouble_r_l_na_tfae Δ).out 3 1
  rw [isNearlyAssociativeBialgebra_iff_double,
    and_iff_right (inferInstance : IsNearlyAssociative (DualAlg Δ)),
    and_iff_right (inferInstance : IsNearlyAssociative A), hna,
    isRAlgebra_drinfeldDouble_iff_mixed, double_eq_e1_iff, double_eq_e2_iff,
    double_eq_e3_iff, double_eq_e4_iff, isBialgebraCompat_iff]
  simp only [forall_and]
  tauto

/-- **Theorem 6.5** (`teo: nearly ass bialgebras comultiplication`, `main.tex:1572`, repaired with
`ξ⁻¹`): over a finitely generated free `NAL`-algebra `A`, `(A, *, Δ)` is a nearly associative
bialgebra iff `(A, Δ)` is an `NAL`-coalgebra satisfying `IsBialgebraCompat Δ`. -/
theorem isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat (Δ : A →ₗ[R] A ⊗[R] A)
    [IsNALAlgebra A] :
    IsNearlyAssociativeBialgebra Δ ↔ IsNALCoalgebra Δ ∧ IsBialgebraCompat Δ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hcomp⟩ ↦ ?_⟩
  · have hD : IsNALAlgebra (DualAlg Δ) :=
      isNALAlgebra_dualAlg_of_isNearlyAssociative_drinfeldDouble h.2.2
    exact ⟨(isNALCoalgebra_iff_isNALAlgebra_dualAlg Δ).mpr hD,
      (isNearlyAssociativeBialgebra_iff_compat Δ).mp h⟩
  · have hD : IsNALAlgebra (DualAlg Δ) := (isNALCoalgebra_iff_isNALAlgebra_dualAlg Δ).mp hc
    exact (isNearlyAssociativeBialgebra_iff_compat Δ).mpr hcomp

/-- Unconditional form of Theorem 6.5 over a finitely generated free `R`-module `A`. -/
theorem isNearlyAssociativeBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyAssociativeBialgebra Δ ↔
      IsNALAlgebra A ∧ IsNALCoalgebra Δ ∧ IsBialgebraCompat Δ := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hc, hcomp⟩ ↦ ?_⟩
  · have hA : IsNALAlgebra A := isNALAlgebra_of_isNearlyAssociative_drinfeldDouble h.2.2
    exact ⟨hA, (isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat Δ).mp h⟩
  · exact (isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat Δ).mpr ⟨hc, hcomp⟩

end CharacterizationProofs

/-! ### 3. Disproof of Theorem 6.5 under `UnrepairedNearlyCoassoc` (`ξ` typo) -/

private def ZeroFourAlg : Type := Fin 4 → ℚ

namespace ZeroFourAlg

private instance instAddCommGroup : AddCommGroup ZeroFourAlg :=
  inferInstanceAs (AddCommGroup (Fin 4 → ℚ))
private instance instModule : Module ℚ ZeroFourAlg := inferInstanceAs (Module ℚ (Fin 4 → ℚ))
private instance instMul : Mul ZeroFourAlg := ⟨fun _ _ ↦ 0⟩
private instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing ZeroFourAlg where
  __ := instAddCommGroup; __ := instMul
  zero_mul _ := rfl; mul_zero _ := rfl
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
private instance instIsScalarTower : IsScalarTower ℚ ZeroFourAlg ZeroFourAlg :=
  ⟨fun _ _ _ ↦ (smul_zero _).symm⟩
private instance instSMulCommClass : SMulCommClass ℚ ZeroFourAlg ZeroFourAlg :=
  ⟨fun _ _ _ ↦ smul_zero _⟩
private instance instIsNALAlgebra : IsNALAlgebra ZeroFourAlg where
  nearly_assoc _ _ _ := rfl
  left_comm_mul _ _ _ := rfl
private def linEquiv : ZeroFourAlg ≃ₗ[ℚ] (Fin 4 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private instance instModuleFree : Module.Free ℚ ZeroFourAlg := Module.Free.of_equiv linEquiv.symm
private instance instModuleFinite : Module.Finite ℚ ZeroFourAlg :=
  Module.Finite.equiv linEquiv.symm

end ZeroFourAlg

/-- Disproof of Theorem 6.5 (`teo: nearly ass bialgebras comultiplication`, `main.tex:1572`)
under `UnrepairedNearlyCoassoc` (`ξ` instead of `ξ⁻¹`): on the `4`-dimensional `NAL`-algebra
`ZeroFourAlg` with zero multiplication, the `erratum_unrepaired_cor_l_implies_r_false`
comultiplication satisfies `UnrepairedNearlyCoassoc Δ`, `IsLCoalgebra Δ`, and
`IsBialgebraCompat Δ`, yet fails `IsNearlyAssociativeBialgebra Δ`. -/
theorem erratum_thm65_unrepaired_false :
    ∃ (C : Type) (_ : NonUnitalNonAssocRing C) (_ : Module ℚ C) (_ : IsScalarTower ℚ C C)
      (_ : SMulCommClass ℚ C C) (_ : Module.Free ℚ C) (_ : Module.Finite ℚ C)
      (Δ : C →ₗ[ℚ] C ⊗[ℚ] C),
      IsNALAlgebra C ∧ UnrepairedNearlyCoassoc Δ ∧ IsLCoalgebra Δ ∧
        IsBialgebraCompat Δ ∧ ¬ IsNearlyAssociativeBialgebra Δ := by
  let e : Fin 4 → ZeroFourAlg := fun k i ↦ if i = k then 1 else 0
  let p : Fin 4 → Module.Dual ℚ ZeroFourAlg := fun k ↦
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Δ : ZeroFourAlg →ₗ[ℚ] ZeroFourAlg ⊗[ℚ] ZeroFourAlg :=
    (p 2).smulRight (e 0 ⊗ₜ[ℚ] e 1) + (p 3).smulRight (e 0 ⊗ₜ[ℚ] e 2 + e 2 ⊗ₜ[ℚ] e 0)
  have he (k i : Fin 4) : (e k) i = if i = k then 1 else 0 := rfl
  have hp (k : Fin 4) (x : ZeroFourAlg) : p k x = x k := rfl
  have hΔ (x : ZeroFourAlg) : Δ x = x 2 • (e 0 ⊗ₜ[ℚ] e 1) +
      x 3 • (e 0 ⊗ₜ[ℚ] e 2 + e 2 ⊗ₜ[ℚ] e 0) := rfl
  have hΔ0 : Δ (e 0) = 0 := by rw [hΔ]; simp [he]
  have hΔ1 : Δ (e 1) = 0 := by rw [hΔ]; simp [he]
  have hΔ2 : Δ (e 2) = e 0 ⊗ₜ[ℚ] e 1 := by rw [hΔ]; simp [he]
  have hΔ3 : Δ (e 3) = e 0 ⊗ₜ[ℚ] e 2 + e 2 ⊗ₜ[ℚ] e 0 := by rw [hΔ]; simp [he]
  refine ⟨ZeroFourAlg, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Δ, inferInstance, ?_, ?_, ?_, fun hb ↦ ?_⟩
  · rw [unrepairedNearlyCoassoc_iff]; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hΔ x]
    simp only [map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      hΔ0, hΔ1, hΔ2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, zero_add,
      add_zero, TensorProduct.assoc_tmul, TensorProduct.cyclicPermRight_symm_tmul]
  · rw [isLCoalgebra_iff]; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hΔ x]
    simp only [map_add, map_smul, LinearMap.lTensor_tmul, hΔ0, hΔ1, hΔ2, TensorProduct.tmul_zero,
      smul_zero, zero_add, add_zero, TensorProduct.leftComm_tmul]
  · rw [isBialgebraCompat_iff]; intro x y
    have hm : ∀ z : ZeroFourAlg, LinearMap.mulLeft ℚ z = 0 ∧ LinearMap.mulRight ℚ z = 0 :=
      fun z ↦ ⟨LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl⟩
    have h0 : x * y = 0 := rfl
    simp [h0, (hm x).1, (hm x).2, (hm y).1, (hm y).2]
  · have hr :=
      ((isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat Δ).mp hb).1.toIsRCoalgebra
    let T := TensorProduct.dualDistrib ℚ ZeroFourAlg (ZeroFourAlg ⊗[ℚ] ZeroFourAlg)
      (p 0 ⊗ₜ[ℚ] TensorProduct.dualDistrib ℚ ZeroFourAlg ZeroFourAlg (p 1 ⊗ₜ[ℚ] p 0))
    have h1 := congrArg T (LinearMap.congr_fun ((isRCoalgebra_iff Δ).mp hr) (e 3))
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΔ3, map_add,
      LinearMap.rTensor_tmul, hΔ0, hΔ2, TensorProduct.zero_tmul, zero_add,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.dualDistrib_apply, hp, he] at h1
    norm_num at h1

end Papers.arxiv_2409_00390

end
