module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04546.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Artinian.Module

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Fitting Decomposition, Maximal Ideals, and Witt-Shift Complements

Formalizes Section 1 and the Witt-shift isotropic complement machinery for Section 2 of
`main.tex` (`arXiv:2409.04546`) under standard Lean axioms:
- Fitting decomposition of a finite-dimensional Hom-Lie algebra with centroid twist map into a
  Lie algebra (`Im(T^n)`) and a nilpotent-twist Hom-Lie algebra (`Ker(T^n)`), together with
  the orthogonal quadratic decomposition when an invariant metric is present.
- Existence of a maximal proper Hom-Lie ideal containing `Ker(T) + Im(T)` when `T` is nilpotent
  and nonzero, and the quotient ideal dichotomy.
- Nondegeneracy of a complement `H` of `I⊥` inside `I` and explicit Witt-shift construction of
  an isotropic complement `S` of `I⊥` inside `H⊥` when `I⊥ ≤ I`.

## Main declarations

- `Papers.arxiv_2409_04546.Ideal.kerTwist`, `Papers.arxiv_2409_04546.Ideal.rangeTwist`,
  `Papers.arxiv_2409_04546.Ideal.fittingKer`, `Papers.arxiv_2409_04546.Ideal.fittingRange`:
  kernel, range, and Fitting ideals of a centroid twist map.
- `Papers.arxiv_2409_04546.fitting_isCompl`,
  `Papers.arxiv_2409_04546.fittingRange_isLieJacobi`,
  `Papers.arxiv_2409_04546.fittingKer_twist_isNilpotent`,
  `Papers.arxiv_2409_04546.fittingHomLieEquiv`,
  `Papers.arxiv_2409_04546.fittingIsometricEquiv`: Fitting and quadratic decompositions.
- `Papers.arxiv_2409_04546.ker_sup_range_lt_top_of_isNilpotent_of_ne_zero`,
  `Papers.arxiv_2409_04546.exists_maximal_ideal_ge_ker_sup_range`,
  `Papers.arxiv_2409_04546.quotient_ideal_dichotomy`: repaired existence of a maximal ideal
  containing `Ker(T) + Im(T)` and quotient ideal dichotomy.
- `Papers.arxiv_2409_04546.isCompl_orthogonal_of_compl_ideal_orthogonal`,
  `Papers.arxiv_2409_04546.isotropicShiftOfOrthCompl`,
  `Papers.arxiv_2409_04546.exists_isotropic_compl_of_compl_ideal_orthogonal`,
  `Papers.arxiv_2409_04546.inf_orthogonal_isCompl_of_isCompl`: Witt isotropic complement
  machinery.

## Source correspondence

- Fitting decomposition (`main.tex:241-259`, Prop. `\ref{T es nilpotente}`):
  `fitting_isCompl`, `fittingRange_isLieJacobi`, `fittingKer_twist_isNilpotent`,
  `fittingHomLieEquiv`, `fittingIsometricEquiv`.
- Maximal ideal containing `Ker(T) + Im(T)` (`main.tex:288-297`, Prop. `\ref{ideal maximal}`(i)
  repaired with `H.twist ≠ 0`, plus quotient ideal dichotomy):
  `ker_sup_range_lt_top_of_isNilpotent_of_ne_zero`, `exists_maximal_ideal_ge_ker_sup_range`,
  `quotient_ideal_dichotomy`.
- Witt isotropic complement (`main.tex:413`):
  `isCompl_orthogonal_of_compl_ideal_orthogonal`, `isotropicShiftOfOrthCompl`,
  `exists_isotropic_compl_of_compl_ideal_orthogonal`, `inf_orthogonal_isCompl_of_isCompl`.

## Formalization Notes

Proposition `\ref{ideal maximal}`(i) (`main.tex:288-293`) claims `Ker(T) + Im(T) ≠ g` from
nilpotency of `T` alone, which fails when `T = 0`. Assuming `H.twist ≠ 0` repairs the claim
and yields a proper maximal ideal containing `Ker(T) + Im(T)`.
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

/-! ### 1. Product Hom-Lie Algebras and Fitting Decomposition -/

section HomLieProd

variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]

/-- Direct product of two Hom-Lie algebras `H₁` and `H₂`. -/
def homLieProd (H₁ : HomLie.Algebra R L₁) (H₂ : HomLie.Algebra R L₂) :
    HomLie.Algebra R (L₁ × L₂) where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (H₁.bracket x.1 y.1, H₂.bracket x.2 y.2)
          map_add' := fun y₁ y₂ ↦ Prod.ext (map_add (H₁.bracket x.1) y₁.1 y₂.1)
            (map_add (H₂.bracket x.2) y₁.2 y₂.2)
          map_smul' := fun r y ↦ Prod.ext (map_smul (H₁.bracket x.1) r y.1)
            (map_smul (H₂.bracket x.2) r y.2) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Prod.ext
        (by simp [LinearMap.add_apply]) (by simp [LinearMap.add_apply])
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Prod.ext
        (by simp [LinearMap.smul_apply]) (by simp [LinearMap.smul_apply]) }
  twist := H₁.twist.prodMap H₂.twist
  bracket_self' x := Prod.ext (H₁.bracket_self x.1) (H₂.bracket_self x.2)
  hom_jacobi' x y z := Prod.ext (H₁.hom_jacobi x.1 y.1 z.1) (H₂.hom_jacobi x.2 y.2 z.2)

@[simp]
theorem homLieProd_bracket_apply (H₁ : HomLie.Algebra R L₁) (H₂ : HomLie.Algebra R L₂)
    (x y : L₁ × L₂) :
    (homLieProd H₁ H₂).bracket x y = (H₁.bracket x.1 y.1, H₂.bracket x.2 y.2) := by
  rfl

@[simp]
theorem homLieProd_twist_apply (H₁ : HomLie.Algebra R L₁) (H₂ : HomLie.Algebra R L₂)
    (x : L₁ × L₂) :
    (homLieProd H₁ H₂).twist x = (H₁.twist x.1, H₂.twist x.2) := by
  rfl

instance instIsCentroidTwist_homLieProd (H₁ : HomLie.Algebra R L₁) (H₂ : HomLie.Algebra R L₂)
    [HomLie.IsCentroidTwist H₁] [HomLie.IsCentroidTwist H₂] :
    HomLie.IsCentroidTwist (homLieProd H₁ H₂) where
  twist_bracket x y := by
    simp only [homLieProd_twist_apply, homLieProd_bracket_apply]
    exact Prod.ext (H₁.twist_bracket_left x.1 y.1) (H₂.twist_bracket_left x.2 y.2)

end HomLieProd

section TwistPowers

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Iterates of a centroid twist map intertwine the left slot of the Hom-Lie bracket. -/
theorem twist_pow_bracket_left (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (n : ℕ) (x y : L) :
    (H.twist ^ n) (H.bracket x y) = H.bracket ((H.twist ^ n) x) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, H.twist_bracket_left]

/-- Iterates of a centroid twist map intertwine the right slot of the Hom-Lie bracket. -/
theorem twist_pow_bracket_right (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (n : ℕ) (x y : L) :
    (H.twist ^ n) (H.bracket x y) = H.bracket x ((H.twist ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, H.twist_bracket_right]

/-- Powers of the restricted twist map on an ideal agree with powers of the ambient twist map. -/
theorem Ideal.coe_toHomLieAlgebra_twist_pow {H : HomLie.Algebra R L} (I : Ideal H)
    (n : ℕ) (x : I) :
    (((I.toHomLieAlgebra.twist ^ n) x : I) : L) = (H.twist ^ n) x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      Ideal.coe_toHomLieAlgebra_twist, ih]

/-- Kernel of `H.twist ^ n` as a Hom-Lie ideal of `H`. -/
def Ideal.kerTwistPow (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] (n : ℕ) :
    Ideal H where
  toSubmodule := LinearMap.ker (H.twist ^ n)
  twist_mem' {x} hx := by
    change (H.twist ^ n) (H.twist x) = 0
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp,
      LinearMap.mem_ker.mp hx, map_zero]
  bracket_mem_left' {x y} hx := by
    change (H.twist ^ n) (H.bracket x y) = 0
    rw [twist_pow_bracket_left H n x y, LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply]

@[simp]
theorem Ideal.kerTwistPow_toSubmodule (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (n : ℕ) :
    (Ideal.kerTwistPow H n).toSubmodule = LinearMap.ker (H.twist ^ n) := by
  rfl

@[simp]
theorem Ideal.mem_kerTwistPow (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (n : ℕ) {x : L} :
    x ∈ Ideal.kerTwistPow H n ↔ (H.twist ^ n) x = 0 := by
  rfl

/-- Range of `H.twist ^ n` as a Hom-Lie ideal of `H`. -/
def Ideal.rangeTwistPow (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] (n : ℕ) :
    Ideal H where
  toSubmodule := LinearMap.range (H.twist ^ n)
  twist_mem' {x} hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨H.twist a, by
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
  bracket_mem_left' {x y} hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨H.bracket a y, twist_pow_bracket_left H n a y⟩

@[simp]
theorem Ideal.rangeTwistPow_toSubmodule (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (n : ℕ) :
    (Ideal.rangeTwistPow H n).toSubmodule = LinearMap.range (H.twist ^ n) := by
  rfl

@[simp]
theorem Ideal.mem_rangeTwistPow (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (n : ℕ) {x : L} :
    x ∈ Ideal.rangeTwistPow H n ↔ ∃ y : L, (H.twist ^ n) y = x := by
  rfl

/-- Kernel of `H.twist` as a Hom-Lie ideal of `H`. -/
def Ideal.kerTwist (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] : Ideal H where
  toSubmodule := LinearMap.ker H.twist
  twist_mem' {x} hx := by
    change H.twist (H.twist x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  bracket_mem_left' {x y} hx := by
    change H.twist (H.bracket x y) = 0
    rw [H.twist_bracket_left, LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply]

@[simp]
theorem Ideal.kerTwist_toSubmodule (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] :
    (Ideal.kerTwist H).toSubmodule = LinearMap.ker H.twist := by
  rfl

@[simp]
theorem Ideal.mem_kerTwist (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] {x : L} :
    x ∈ Ideal.kerTwist H ↔ H.twist x = 0 := by
  rfl

/-- Range of `H.twist` as a Hom-Lie ideal of `H`. -/
def Ideal.rangeTwist (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] : Ideal H where
  toSubmodule := LinearMap.range H.twist
  twist_mem' {x} hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨H.twist a, rfl⟩
  bracket_mem_left' {x y} hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨H.bracket a y, H.twist_bracket_left a y⟩

@[simp]
theorem Ideal.rangeTwist_toSubmodule (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] :
    (Ideal.rangeTwist H).toSubmodule = LinearMap.range H.twist := by
  rfl

@[simp]
theorem Ideal.mem_rangeTwist (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] {x : L} :
    x ∈ Ideal.rangeTwist H ↔ ∃ y : L, H.twist y = x := by
  rfl

end TwistPowers

section FittingDecomposition

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- Fitting kernel ideal `Ker(T^d)` where `d = finrank K L`. -/
noncomputable def Ideal.fittingKer (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    Ideal H :=
  Ideal.kerTwistPow H (Module.finrank K L)

@[simp]
theorem Ideal.fittingKer_toSubmodule (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    (Ideal.fittingKer H).toSubmodule = LinearMap.ker (H.twist ^ Module.finrank K L) := by
  rfl

@[simp]
theorem Ideal.mem_fittingKer (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] {x : L} :
    x ∈ Ideal.fittingKer H ↔ (H.twist ^ Module.finrank K L) x = 0 := by
  rfl

/-- Fitting image ideal `Im(T^d)` where `d = finrank K L`. -/
noncomputable def Ideal.fittingRange (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    Ideal H :=
  Ideal.rangeTwistPow H (Module.finrank K L)

@[simp]
theorem Ideal.fittingRange_toSubmodule (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    (Ideal.fittingRange H).toSubmodule = LinearMap.range (H.twist ^ Module.finrank K L) := by
  rfl

@[simp]
theorem Ideal.mem_fittingRange (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] {x : L} :
    x ∈ Ideal.fittingRange H ↔ ∃ y : L, (H.twist ^ Module.finrank K L) y = x := by
  rfl

private lemma range_pow_le_range_pow {f : Module.End K L} {m n : ℕ} (hmn : m ≤ n) :
    LinearMap.range (f ^ n) ≤ LinearMap.range (f ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rintro _ ⟨x, rfl⟩
  exact ⟨(f ^ k) x, by rw [← mul_apply_eq_comp, ← pow_add]⟩

/-- The `d`-th power of the twist map vanishes on `Ideal.fittingKer H`. -/
theorem fittingKer_twist_pow_finrank (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    (Ideal.fittingKer H).toHomLieAlgebra.twist ^ Module.finrank K L = 0 := by
  ext x
  rw [LinearMap.zero_apply, Ideal.coe_toHomLieAlgebra_twist_pow, ZeroMemClass.coe_zero]
  exact x.2

/-- The restricted twist map on `Ideal.fittingKer H` is nilpotent. -/
theorem fittingKer_twist_isNilpotent (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    IsNilpotent (Ideal.fittingKer H).toHomLieAlgebra.twist :=
  ⟨Module.finrank K L, fittingKer_twist_pow_finrank H⟩

variable [FiniteDimensional K L]

private lemma iSup_ker_pow_eq_finrank (f : Module.End K L) :
    (⨆ n : ℕ, LinearMap.ker (f ^ n)) = LinearMap.ker (f ^ Module.finrank K L) := by
  apply le_antisymm
  · exact iSup_le fun n ↦ Module.End.ker_pow_le_ker_pow_finrank f n
  · exact le_iSup (fun n : ℕ ↦ LinearMap.ker (f ^ n)) (Module.finrank K L)

private lemma iInf_range_pow_eq_finrank (f : Module.End K L) :
    (⨅ n : ℕ, LinearMap.range (f ^ n)) = LinearMap.range (f ^ Module.finrank K L) := by
  apply le_antisymm
  · exact iInf_le (fun n : ℕ ↦ LinearMap.range (f ^ n)) (Module.finrank K L)
  · refine le_iInf fun n ↦ ?_
    rcases le_total n (Module.finrank K L) with hn | hn
    · exact range_pow_le_range_pow hn
    · have hle : LinearMap.range (f ^ n) ≤ LinearMap.range (f ^ Module.finrank K L) :=
        range_pow_le_range_pow hn
      have hker : LinearMap.ker (f ^ n) = LinearMap.ker (f ^ Module.finrank K L) :=
        Module.End.ker_pow_eq_ker_pow_finrank_of_le hn
      have hdim :
          Module.finrank K (LinearMap.range (f ^ n)) =
            Module.finrank K (LinearMap.range (f ^ Module.finrank K L)) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ n)
        have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ Module.finrank K L)
        rw [hker] at h1
        omega
      exact (Submodule.eq_of_le_of_finrank_eq hle hdim).ge

/-- Fitting direct-sum decomposition `L = Im(T^d) ⊕ Ker(T^d)`. -/
theorem fitting_isCompl (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    IsCompl (Ideal.fittingRange H).toSubmodule (Ideal.fittingKer H).toSubmodule := by
  have hcomp := (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow H.twist).symm
  rw [iSup_ker_pow_eq_finrank H.twist, iInf_range_pow_eq_finrank H.twist] at hcomp
  exact hcomp

/-- The twist map restricts to a bijective endomorphism of `Ideal.fittingRange H`. -/
theorem fittingRange_twist_bijective (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    Function.Bijective (Ideal.fittingRange H).toHomLieAlgebra.twist := by
  have hinj : Function.Injective (Ideal.fittingRange H).toHomLieAlgebra.twist := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx0 : H.twist x.1 = 0 := by
      have hx' := congrArg Subtype.val hx
      rw [Ideal.coe_toHomLieAlgebra_twist] at hx'
      exact hx'
    have hx_ker1 : x.1 ∈ LinearMap.ker (H.twist ^ 1) := by
      simpa using hx0
    have hx_ker : x.1 ∈ Ideal.fittingKer H :=
      Module.End.ker_pow_le_ker_pow_finrank H.twist 1 hx_ker1
    have hx_bot : x.1 ∈ (⊥ : Submodule K L) :=
      (fitting_isCompl H).disjoint.le_bot ⟨x.2, hx_ker⟩
    exact Subtype.ext ((Submodule.mem_bot K).mp hx_bot)
  have hfin : FiniteDimensional K ↥(Ideal.fittingRange H) :=
    Module.Finite.of_injective (Ideal.fittingRange H).toSubmodule.subtype Subtype.val_injective
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The induced Hom-Lie structure on `Ideal.fittingRange H` satisfies the Jacobi identity. -/
theorem fittingRange_isLieJacobi (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    IsLieJacobi (Ideal.fittingRange H).toHomLieAlgebra := by
  rw [isLieJacobi_iff]
  intro x y z
  exact HomLie.Algebra.IsCentroidTwist.jacobi_of_bijective
    (HomLie.Algebra.isCentroidTwist_of_inst (Ideal.fittingRange H).toHomLieAlgebra)
    (fittingRange_twist_bijective H) x y z

private noncomputable def idealProdLinearEquiv
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {H : HomLie.Algebra R M} {I₁ I₂ : Ideal H}
    (hcomp : IsCompl I₁.toSubmodule I₂.toSubmodule) :
    (↥I₁ × ↥I₂) ≃ₗ[R] M :=
  let φ : (↥I₁ × ↥I₂) →ₗ[R] M :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun p q ↦ by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel
      map_smul' := fun r p ↦ by
        change r • p.1.1 + r • p.2.1 = r • (p.1.1 + p.2.1)
        rw [smul_add] }
  have hbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      have hp' : p.1.1 + p.2.1 = 0 := hp
      have hp1 : p.1.1 = -p.2.1 := eq_neg_of_add_eq_zero_left hp'
      have hmem : p.1.1 ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨p.1.2, by rw [hp1]; exact neg_mem p.2.2⟩
      have h1 : p.1.1 = 0 := (Submodule.mem_bot R).mp (hcomp.disjoint.le_bot hmem)
      have h2 : p.2.1 = 0 := by
        rw [h1, zero_add] at hp'
        exact hp'
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro m
      have hm : m ∈ I₁.toSubmodule ⊔ I₂.toSubmodule := by
        rw [hcomp.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  LinearEquiv.ofBijective φ hbij

private lemma idealProdLinearEquiv_apply
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {H : HomLie.Algebra R M} {I₁ I₂ : Ideal H}
    (hcomp : IsCompl I₁.toSubmodule I₂.toSubmodule) (x : ↥I₁ × ↥I₂) :
    idealProdLinearEquiv hcomp x = x.1.1 + x.2.1 := by
  rfl

private noncomputable def idealDirectSumHomLieEquivAux
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {H : HomLie.Algebra R M} {I₁ I₂ : Ideal H}
    (hcomp : IsCompl I₁.toSubmodule I₂.toSubmodule) :
    HomLie.Equiv (homLieProd I₁.toHomLieAlgebra I₂.toHomLieAlgebra) H where
  toLinearEquiv := idealProdLinearEquiv hcomp
  map_bracket' x y := by
    have h12 : H.bracket x.1.1 y.2.1 = 0 := by
      have hmem : H.bracket x.1.1 y.2.1 ∈ (⊥ : Submodule R M) :=
        hcomp.disjoint.le_bot ⟨I₁.bracket_mem_left x.1.2, I₂.bracket_mem_right y.2.2⟩
      exact (Submodule.mem_bot R).mp hmem
    have h21 : H.bracket x.2.1 y.1.1 = 0 := by
      have hmem : H.bracket x.2.1 y.1.1 ∈ (⊥ : Submodule R M) :=
        hcomp.disjoint.le_bot ⟨I₁.bracket_mem_right y.1.2, I₂.bracket_mem_left x.2.2⟩
      exact (Submodule.mem_bot R).mp hmem
    simp only [idealProdLinearEquiv_apply, homLieProd_bracket_apply,
      Ideal.coe_toHomLieAlgebra_bracket, map_add, LinearMap.add_apply, h12, h21,
      add_zero, zero_add]
  map_twist' x := by
    simp only [idealProdLinearEquiv_apply, homLieProd_twist_apply,
      Ideal.coe_toHomLieAlgebra_twist, map_add]

/-- Hom-Lie equivalence induced by a direct-sum decomposition into two complementary ideals. -/
noncomputable def idealDirectSumHomLieEquiv
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {H : HomLie.Algebra R M} {I₁ I₂ : Ideal H}
    (hcomp : IsCompl I₁.toSubmodule I₂.toSubmodule) :
    HomLie.Equiv H (homLieProd I₁.toHomLieAlgebra I₂.toHomLieAlgebra) :=
  (idealDirectSumHomLieEquivAux hcomp).symm

@[simp]
theorem idealDirectSumHomLieEquiv_symm_apply
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {H : HomLie.Algebra R M} {I₁ I₂ : Ideal H}
    (hcomp : IsCompl I₁.toSubmodule I₂.toSubmodule) (x : ↥I₁ × ↥I₂) :
    (idealDirectSumHomLieEquiv hcomp).symm x = x.1.1 + x.2.1 := by
  change (idealDirectSumHomLieEquivAux hcomp).symm.symm x = x.1.1 + x.2.1
  rw [HomLie.Equiv.symm_symm]
  rfl

/-- Direct-sum Hom-Lie equivalence `H ≃ Im(T^d) × Ker(T^d)`. -/
noncomputable def fittingHomLieEquiv (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H] :
    HomLie.Equiv H
      (homLieProd (Ideal.fittingRange H).toHomLieAlgebra
        (Ideal.fittingKer H).toHomLieAlgebra) :=
  idealDirectSumHomLieEquiv (fitting_isCompl H)

@[simp]
theorem fittingHomLieEquiv_symm_apply (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H]
    (x : ↥(Ideal.fittingRange H) × ↥(Ideal.fittingKer H)) :
    (fittingHomLieEquiv H).symm x = x.1.1 + x.2.1 := by
  exact idealDirectSumHomLieEquiv_symm_apply (fitting_isCompl H) x

end FittingDecomposition

section QuadraticFitting

variable {R K L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Iterates of a quadratic twist map are self-adjoint with respect to `Q.metric`. -/
theorem twist_pow_isSelfAdjoint (Q : HomLie.QuadraticAlgebra R L) (n : ℕ) (x y : L) :
    Q.metric ((Q.twist ^ n) x) y = Q.metric x ((Q.twist ^ n) y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    conv_rhs => rw [pow_succ, mul_apply_eq_comp]
    rw [Q.twist_isSelfAdjoint, ih]

variable [Field K] [Module K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- In a finite-dimensional quadratic Hom-Lie algebra, `Ker(T^d) = Im(T^d)⊥`. -/
theorem fittingKer_eq_orthogonal_fittingRange (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    Ideal.fittingKer Q.toAlgebra = Ideal.orthogonal Q (Ideal.fittingRange Q.toAlgebra) := by
  ext x
  rw [Ideal.mem_fittingKer, Ideal.mem_orthogonal]
  constructor
  · intro hx y hy
    obtain ⟨z, rfl⟩ := hy
    rw [Q.metric_symm, ← twist_pow_isSelfAdjoint, hx, map_zero, LinearMap.zero_apply]
  · intro hx
    apply Q.metric_nondegenerate.1
    intro z
    rw [twist_pow_isSelfAdjoint, Q.metric_symm]
    exact hx ((Q.twist ^ Module.finrank K L) z) ⟨z, rfl⟩

/-- In a finite-dimensional quadratic Hom-Lie algebra, `Im(T^d) = Ker(T^d)⊥`. -/
theorem fittingRange_eq_orthogonal_fittingKer (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    Ideal.fittingRange Q.toAlgebra = Ideal.orthogonal Q (Ideal.fittingKer Q.toAlgebra) := by
  apply Ideal.toSubmodule_injective
  rw [fittingKer_eq_orthogonal_fittingRange Q, Ideal.orthogonal_toSubmodule,
    Ideal.orthogonal_toSubmodule,
    LinearMap.BilinForm.orthogonal_orthogonal Q.metric_nondegenerate Q.metric_isRefl]

private def idealToQuadraticOfIsCompl (Q : HomLie.QuadraticAlgebra K L)
    (I : Ideal Q.toAlgebra)
    (hcomp : IsCompl I.toSubmodule (Q.metric.orthogonal I.toSubmodule)) :
    HomLie.QuadraticAlgebra K ↥I where
  __ := I.toHomLieAlgebra
  metric := Q.metric.restrict I.toSubmodule
  metric_isSymm' := ⟨fun x y ↦ Q.metric_symm x.1 y.1⟩
  metric_nondegenerate' := by
    have hsep : (Q.metric.restrict I.toSubmodule).SeparatingLeft := by
      intro x hx
      apply Subtype.ext
      apply Q.metric_nondegenerate.1
      intro z
      have hz : z ∈ I.toSubmodule ⊔ Q.metric.orthogonal I.toSubmodule := by
        rw [hcomp.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      have hxb : Q.metric x.1 b = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hb) x.1 x.2
      have hxa : Q.metric x.1 a = 0 := hx ⟨a, ha⟩
      rw [map_add, hxa, hxb, add_zero]
    refine ⟨hsep, fun y hy ↦ hsep y fun x ↦ ?_⟩
    change Q.metric y.1 x.1 = 0
    rw [Q.metric_symm]
    exact hy x
  metric_invariant' x y z := by
    change Q.metric ((I.toHomLieAlgebra.bracket x y : I) : L) z.1 =
      Q.metric x.1 ((I.toHomLieAlgebra.bracket y z : I) : L)
    rw [Ideal.coe_toHomLieAlgebra_bracket, Ideal.coe_toHomLieAlgebra_bracket, Q.metric_invariant]
  twist_isSelfAdjoint' x y := by
    change Q.metric ((I.toHomLieAlgebra.twist x : I) : L) y.1 =
      Q.metric x.1 ((I.toHomLieAlgebra.twist y : I) : L)
    rw [Ideal.coe_toHomLieAlgebra_twist, Ideal.coe_toHomLieAlgebra_twist, Q.twist_isSelfAdjoint]

/-- Induced quadratic Hom-Lie algebra structure on the Fitting range `Im(T^d)`. -/
noncomputable def fittingRangeQuadratic (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    HomLie.QuadraticAlgebra K ↥(Ideal.fittingRange Q.toAlgebra) :=
  idealToQuadraticOfIsCompl Q (Ideal.fittingRange Q.toAlgebra) (by
    rw [← Ideal.orthogonal_toSubmodule, ← fittingKer_eq_orthogonal_fittingRange Q]
    exact fitting_isCompl Q.toAlgebra)

/-- Induced quadratic Hom-Lie algebra structure on the Fitting kernel `Ker(T^d)`. -/
noncomputable def fittingKerQuadratic (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    HomLie.QuadraticAlgebra K ↥(Ideal.fittingKer Q.toAlgebra) :=
  idealToQuadraticOfIsCompl Q (Ideal.fittingKer Q.toAlgebra) (by
    rw [← Ideal.orthogonal_toSubmodule, ← fittingRange_eq_orthogonal_fittingKer Q]
    exact (fitting_isCompl Q.toAlgebra).symm)

@[simp]
theorem fittingRangeQuadratic_toAlgebra (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    (fittingRangeQuadratic Q).toAlgebra = (Ideal.fittingRange Q.toAlgebra).toHomLieAlgebra := by
  rfl

@[simp]
theorem fittingKerQuadratic_toAlgebra (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    (fittingKerQuadratic Q).toAlgebra = (Ideal.fittingKer Q.toAlgebra).toHomLieAlgebra := by
  rfl

@[simp]
theorem fittingRangeQuadratic_metric_apply (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] (x y : Ideal.fittingRange Q.toAlgebra) :
    (fittingRangeQuadratic Q).metric x y = Q.metric x.1 y.1 := by
  rfl

@[simp]
theorem fittingKerQuadratic_metric_apply (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] (x y : Ideal.fittingKer Q.toAlgebra) :
    (fittingKerQuadratic Q).metric x y = Q.metric x.1 y.1 := by
  rfl

instance instIsCentroidTwist_fittingRangeQuadratic (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    HomLie.IsCentroidTwist (fittingRangeQuadratic Q).toAlgebra := by
  rw [fittingRangeQuadratic_toAlgebra]
  exact Ideal.instIsCentroidTwist (Ideal.fittingRange Q.toAlgebra)

instance instIsCentroidTwist_fittingKerQuadratic (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    HomLie.IsCentroidTwist (fittingKerQuadratic Q).toAlgebra := by
  rw [fittingKerQuadratic_toAlgebra]
  exact Ideal.instIsCentroidTwist (Ideal.fittingKer Q.toAlgebra)

/-- The Fitting range quadratic summand satisfies the classical Jacobi identity. -/
theorem fittingRangeQuadratic_isLieJacobi (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    IsLieJacobi (fittingRangeQuadratic Q).toAlgebra := by
  rw [fittingRangeQuadratic_toAlgebra]
  exact fittingRange_isLieJacobi Q.toAlgebra

/-- The twist map on the Fitting kernel quadratic summand is nilpotent. -/
theorem fittingKerQuadratic_twist_isNilpotent (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    IsNilpotent (fittingKerQuadratic Q).twist := by
  rw [fittingKerQuadratic_toAlgebra]
  exact fittingKer_twist_isNilpotent Q.toAlgebra

private lemma fittingProd_map_bracket (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra]
    (x y : ↥(Ideal.fittingRange Q.toAlgebra) × ↥(Ideal.fittingKer Q.toAlgebra)) :
    let e := idealProdLinearEquiv (fitting_isCompl Q.toAlgebra)
    e (((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)).bracket x y) =
      Q.bracket (e x) (e y) := by
  dsimp only
  have hcomp := fitting_isCompl Q.toAlgebra
  have h12 : Q.bracket x.1.1 y.2.1 = 0 := by
    have hmem : Q.bracket x.1.1 y.2.1 ∈
        (Ideal.fittingRange Q.toAlgebra).toSubmodule ⊓
          (Ideal.fittingKer Q.toAlgebra).toSubmodule :=
      ⟨(Ideal.fittingRange Q.toAlgebra).bracket_mem_left x.1.2,
       (Ideal.fittingKer Q.toAlgebra).bracket_mem_right y.2.2⟩
    exact (Submodule.mem_bot K).mp (hcomp.disjoint.le_bot hmem)
  have h21 : Q.bracket x.2.1 y.1.1 = 0 := by
    have hmem : Q.bracket x.2.1 y.1.1 ∈
        (Ideal.fittingRange Q.toAlgebra).toSubmodule ⊓
          (Ideal.fittingKer Q.toAlgebra).toSubmodule :=
      ⟨(Ideal.fittingRange Q.toAlgebra).bracket_mem_right y.1.2,
       (Ideal.fittingKer Q.toAlgebra).bracket_mem_left x.2.2⟩
    exact (Submodule.mem_bot K).mp (hcomp.disjoint.le_bot hmem)
  have hbr1 :
      (((fittingRangeQuadratic Q).bracket x.1 y.1 :
        Ideal.fittingRange Q.toAlgebra) : L) = Q.bracket x.1.1 y.1.1 := by
    rw [fittingRangeQuadratic_toAlgebra, Ideal.coe_toHomLieAlgebra_bracket]
  have hbr2 :
      (((fittingKerQuadratic Q).bracket x.2 y.2 :
        Ideal.fittingKer Q.toAlgebra) : L) = Q.bracket x.2.1 y.2.1 := by
    rw [fittingKerQuadratic_toAlgebra, Ideal.coe_toHomLieAlgebra_bracket]
  rw [HomLie.QuadraticAlgebra.prod_bracket_apply, idealProdLinearEquiv_apply,
    idealProdLinearEquiv_apply, idealProdLinearEquiv_apply, hbr1, hbr2]
  change Q.bracket x.1.1 y.1.1 + Q.bracket x.2.1 y.2.1 =
    Q.bracket (x.1.1 + x.2.1) (y.1.1 + y.2.1)
  simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]

private lemma fittingProd_map_twist (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra]
    (x : ↥(Ideal.fittingRange Q.toAlgebra) × ↥(Ideal.fittingKer Q.toAlgebra)) :
    let e := idealProdLinearEquiv (fitting_isCompl Q.toAlgebra)
    e (((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)).twist x) =
      Q.twist (e x) := by
  dsimp only
  have htw1 :
      (((fittingRangeQuadratic Q).twist x.1 :
        Ideal.fittingRange Q.toAlgebra) : L) = Q.twist x.1.1 := by
    rw [fittingRangeQuadratic_toAlgebra, Ideal.coe_toHomLieAlgebra_twist]
  have htw2 :
      (((fittingKerQuadratic Q).twist x.2 :
        Ideal.fittingKer Q.toAlgebra) : L) = Q.twist x.2.1 := by
    rw [fittingKerQuadratic_toAlgebra, Ideal.coe_toHomLieAlgebra_twist]
  rw [HomLie.QuadraticAlgebra.prod_twist_apply, idealProdLinearEquiv_apply,
    idealProdLinearEquiv_apply, htw1, htw2, map_add]

private lemma fittingProd_map_metric (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra]
    (x y : ↥(Ideal.fittingRange Q.toAlgebra) × ↥(Ideal.fittingKer Q.toAlgebra)) :
    let e := idealProdLinearEquiv (fitting_isCompl Q.toAlgebra)
    Q.metric (e x) (e y) =
      ((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)).metric x y := by
  dsimp only
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  have horth := fittingKer_eq_orthogonal_fittingRange Q
  have hx2y1 : Q.metric y₁.1 x₂.1 = 0 := by
    have hx2 : x₂.1 ∈ Ideal.orthogonal Q (Ideal.fittingRange Q.toAlgebra) := by
      rw [← horth]; exact x₂.2
    exact (Ideal.mem_orthogonal.mp hx2) y₁.1 y₁.2
  have hx1y2 : Q.metric x₁.1 y₂.1 = 0 := by
    have hy2 : y₂.1 ∈ Ideal.orthogonal Q (Ideal.fittingRange Q.toAlgebra) := by
      rw [← horth]; exact y₂.2
    exact (Ideal.mem_orthogonal.mp hy2) x₁.1 x₁.2
  have hx2y1' : Q.metric x₂.1 y₁.1 = 0 := by
    rw [Q.metric_symm]; exact hx2y1
  simp only [HomLie.QuadraticAlgebra.prod_metric_apply, fittingRangeQuadratic_metric_apply,
    fittingKerQuadratic_metric_apply, idealProdLinearEquiv_apply, map_add,
    LinearMap.add_apply, hx1y2, hx2y1', add_zero, zero_add]

/-- Orthogonal quadratic Fitting decomposition `Q ≃ Im(T^d) × Ker(T^d)`. -/
noncomputable def fittingIsometricEquiv (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    IsometricEquiv Q ((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)) :=
  let e := idealProdLinearEquiv (fitting_isCompl Q.toAlgebra)
  { toLinearEquiv := e.symm
    map_bracket' := fun x y ↦ by
      apply e.injective
      change e (e.symm (Q.bracket x y)) =
        e (((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)).bracket (e.symm x) (e.symm y))
      rw [e.apply_symm_apply, fittingProd_map_bracket Q (e.symm x) (e.symm y),
        e.apply_symm_apply, e.apply_symm_apply]
    map_twist' := fun x ↦ by
      apply e.injective
      change e (e.symm (Q.twist x)) =
        e (((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)).twist (e.symm x))
      rw [e.apply_symm_apply, fittingProd_map_twist Q (e.symm x), e.apply_symm_apply]
    map_metric' := fun x y ↦ by
      change ((fittingRangeQuadratic Q).prod (fittingKerQuadratic Q)).metric
        (e.symm x) (e.symm y) = Q.metric x y
      rw [← fittingProd_map_metric Q (e.symm x) (e.symm y),
        e.apply_symm_apply, e.apply_symm_apply] }

@[simp]
theorem fittingIsometricEquiv_apply_add (Q : HomLie.QuadraticAlgebra K L)
    [HomLie.IsCentroidTwist Q.toAlgebra]
    (x₁ : Ideal.fittingRange Q.toAlgebra) (x₂ : Ideal.fittingKer Q.toAlgebra) :
    fittingIsometricEquiv Q (x₁.1 + x₂.1) = (x₁, x₂) := by
  let e := idealProdLinearEquiv (fitting_isCompl Q.toAlgebra)
  rw [← IsometricEquiv.toEquiv_apply, ← HomLie.Equiv.toLinearEquiv_apply]
  change e.symm (x₁.1 + x₂.1) = (x₁, x₂)
  exact e.symm_apply_eq.mpr rfl

end QuadraticFitting

/-! ### 2. Maximal Ideal Containing `Ker(T) + Im(T)` and Quotient Dichotomy -/

section MaximalIdeal

/-- Repaired Proposition (`ideal maximal`, part (i)): if `H.twist` is nilpotent and nonzero,
then `Ker(H.twist) ⊔ Im(H.twist)` is a proper submodule of `L`. -/
theorem ker_sup_range_lt_top_of_isNilpotent_of_ne_zero
    {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLie.Algebra R L) (hNil : IsNilpotent H.twist) (hne : H.twist ≠ 0) :
    LinearMap.ker H.twist ⊔ LinearMap.range H.twist < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hrange2 : LinearMap.range H.twist ≤ LinearMap.range (H.twist ^ 2) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ LinearMap.ker H.twist ⊔ LinearMap.range H.twist := by
      rw [htop]; trivial
    obtain ⟨a, ha, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨c, ?_⟩
    rw [pow_two, mul_apply_eq_comp, map_add, LinearMap.mem_ker.mp ha, zero_add]
  have hpow : ∀ m : ℕ, LinearMap.range H.twist ≤ LinearMap.range (H.twist ^ (m + 1)) := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, pow_one]
    | succ m ih =>
      rintro y hy
      obtain ⟨c, rfl⟩ := hrange2 hy
      have hfc : H.twist c ∈ LinearMap.range H.twist := ⟨c, rfl⟩
      obtain ⟨d, hd⟩ := ih hfc
      refine ⟨d, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hd, ← mul_apply_eq_comp, ← pow_two]
  obtain ⟨k, hk⟩ := hNil
  cases k with
  | zero =>
    apply hne
    ext x
    have hx : (1 : Module.End R L) x = 0 := by rw [← pow_zero H.twist, hk]; rfl
    have h1 : x = 0 := hx
    rw [h1, map_zero, LinearMap.zero_apply]
  | succ m =>
    apply hne
    ext x
    have hx : H.twist x ∈ LinearMap.range (H.twist ^ (m + 1)) := hpow m ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [hk, LinearMap.zero_apply] at hy
    exact hy.symm

/-- Repaired Proposition (`ideal maximal`, part (i)): for a finite-dimensional Hom-Lie algebra `H`
with nilpotent nonzero centroid twist map, there exists a maximal proper ideal of `H`
containing `Ker(H.twist) + Im(H.twist)`. -/
theorem exists_maximal_ideal_ge_ker_sup_range
    {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    (H : HomLie.Algebra K L) [HomLie.IsCentroidTwist H]
    (hNil : IsNilpotent H.twist) (hne : H.twist ≠ 0) :
    ∃ I : Ideal H, I < ⊤ ∧
      LinearMap.ker H.twist ≤ I.toSubmodule ∧
      LinearMap.range H.twist ≤ I.toSubmodule ∧
      ∀ J : Ideal H, I ≤ J → J = I ∨ J = ⊤ := by
  let I₀ : Ideal H := Ideal.kerTwist H ⊔ Ideal.rangeTwist H
  have hI₀_lt : I₀ < ⊤ := by
    change I₀.toSubmodule < (⊤ : Ideal H).toSubmodule
    rw [Ideal.sup_toSubmodule, Ideal.kerTwist_toSubmodule, Ideal.rangeTwist_toSubmodule,
      Ideal.top_toSubmodule]
    exact ker_sup_range_lt_top_of_isNilpotent_of_ne_zero H hNil hne
  let N : Set ℕ := {n : ℕ | ∃ I : Ideal H, I₀ ≤ I ∧ I < ⊤ ∧ Module.finrank K I.toSubmodule = n}
  have hN_ne : N.Nonempty := ⟨Module.finrank K I₀.toSubmodule, I₀, le_rfl, hI₀_lt, rfl⟩
  have hN_bdd : BddAbove N := ⟨Module.finrank K L, by
    rintro n ⟨I, _, _, rfl⟩
    exact Submodule.finrank_le I.toSubmodule⟩
  obtain ⟨I, hI₀I, hI_lt, hI_rank⟩ := Nat.sSup_mem hN_ne hN_bdd
  refine ⟨I, hI_lt, ?_, ?_, ?_⟩
  · exact le_trans (le_sup_left : (Ideal.kerTwist H).toSubmodule ≤ I₀.toSubmodule) hI₀I
  · exact le_trans (le_sup_right : (Ideal.rangeTwist H).toSubmodule ≤ I₀.toSubmodule) hI₀I
  · intro J hIJ
    by_cases hJ_top : J = ⊤
    · exact Or.inr hJ_top
    · left
      have hJ_lt : J < ⊤ := lt_top_iff_ne_top.mpr hJ_top
      have hJ_mem : Module.finrank K J.toSubmodule ∈ N :=
        ⟨J, le_trans hI₀I hIJ, hJ_lt, rfl⟩
      have hJ_le : Module.finrank K J.toSubmodule ≤ Module.finrank K I.toSubmodule := by
        rw [hI_rank]
        exact le_csSup hN_bdd hJ_mem
      have h_eq := Submodule.eq_of_le_of_finrank_eq hIJ
        (le_antisymm (Submodule.finrank_mono hIJ) hJ_le)
      exact (Ideal.toSubmodule_injective h_eq).symm

/-- Quotient ideal dichotomy: when `I < ⊤` is maximal among ideals of `H` containing
`Ker(H.twist) ⊔ Im(H.twist)`, the quotient Lie algebra `Ideal.QuotientLie I hker` is nontrivial
and has no proper nonzero `LieIdeal`. -/
theorem quotient_ideal_dichotomy
    {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    {I : Ideal H} (hI_lt : I < ⊤)
    (hker : LinearMap.ker H.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range H.twist ≤ I.toSubmodule)
    (hI_max : ∀ J : Ideal H, I ≤ J → J = I ∨ J = ⊤) :
    Nontrivial (Ideal.QuotientLie I hker) ∧
      ∀ J : LieIdeal R (Ideal.QuotientLie I hker), J = ⊥ ∨ J = ⊤ := by
  refine ⟨?_, Ideal.quotient_lieIdeal_eq_bot_or_top hker hrange hI_max⟩
  have hne_top : I ≠ ⊤ := ne_of_lt hI_lt
  have hex : ∃ x : L, x ∉ I := by
    by_contra h
    push Not at h
    apply hne_top
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ h x⟩
  obtain ⟨x, hx⟩ := hex
  refine ⟨⟨Ideal.quotientLieMk I hker x, 0, ?_⟩⟩
  rw [ne_eq, Ideal.quotientLieMk_eq_zero]
  exact hx

end MaximalIdeal

/-! ### 3. Witt Isotropic Complement Machinery -/

section WittShift

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]

private lemma finrank_add_finrank_of_isCompl {p q : Submodule K L} (h : IsCompl p q) :
    Module.finrank K p + Module.finrank K q = Module.finrank K L := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p q
  rw [h.sup_eq_top, h.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  exact hsum.symm

/-- Any complement `Hsub` of `I⊥` inside an ideal `I` is nondegenerate (`Hsub ⊕ Hsub⊥ = L`). -/
theorem isCompl_orthogonal_of_compl_ideal_orthogonal
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    {Hsub : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule) :
    IsCompl Hsub (Q.metric.orthogonal Hsub) := by
  rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint Q.metric_isRefl, disjoint_iff_inf_le]
  intro x ⟨hxH, hxHperp⟩
  have hx_orthI : x ∈ (Ideal.orthogonal Q I).toSubmodule := by
    rw [Ideal.orthogonal_toSubmodule, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    have hy_sup : y ∈ Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule := by
      rw [hH_sup]; exact hy
    obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.mp hy_sup
    have hhx : Q.metric h x = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hxHperp) h hh
    have hzx : Q.metric z x = 0 := by
      rw [Q.metric_symm]
      exact (Ideal.mem_orthogonal.mp hz) x (hH_le hxH)
    rw [map_add, LinearMap.add_apply, hhx, hzx, add_zero]
  exact hH_disj.le_bot ⟨hxH, hx_orthI⟩

/-- When `Hsub` complements `I⊥` inside `I` and `S₀` complements `I⊥` inside `Hsub⊥`,
`S₀` is a direct-sum complement of `I` in `L`. -/
theorem isCompl_of_orth_compl
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    {Hsub S₀ : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub)
    (hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule)
    (hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub) :
    IsCompl S₀ I.toSubmodule := by
  have hH_comp := isCompl_orthogonal_of_compl_ideal_orthogonal hH_le hH_disj hH_sup
  constructor
  · rw [disjoint_iff_inf_le]
    intro x ⟨hxS, hxI⟩
    have hxI' : x ∈ Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule := by
      rw [hH_sup]; exact hxI
    obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.mp hxI'
    have hzHperp : z ∈ Q.metric.orthogonal Hsub := by
      rw [Ideal.orthogonal_toSubmodule] at hz
      exact LinearMap.BilinForm.orthogonal_le hH_le hz
    have h_mem : h ∈ Hsub ⊓ Q.metric.orthogonal Hsub := by
      refine ⟨hh, ?_⟩
      have hdiff : (h + z) - z ∈ Q.metric.orthogonal Hsub :=
        Submodule.sub_mem _ (hS₀_le hxS) hzHperp
      simpa using hdiff
    have hh0 : h = 0 := (Submodule.mem_bot K).mp (hH_comp.disjoint.le_bot h_mem)
    rw [hh0, zero_add] at hxS ⊢
    exact hS₀_disj.le_bot ⟨hxS, hz⟩
  · rw [codisjoint_iff_le_sup, top_le_iff]
    symm
    calc (⊤ : Submodule K L)
        = Hsub ⊔ Q.metric.orthogonal Hsub := hH_comp.sup_eq_top.symm
      _ = Hsub ⊔ (S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule) := by rw [hS₀_sup]
      _ = S₀ ⊔ (Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule) := by
          rw [sup_left_comm]
      _ = S₀ ⊔ I.toSubmodule := by rw [hH_sup]

/-- Perfect pairing `I⊥ ≃ₗ[K] Dual K S₀` induced by `Q.metric`. -/
noncomputable def orthIdealPairingEquivDual
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    {Hsub S₀ : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub)
    (hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule)
    (hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub) :
    ↥(Ideal.orthogonal Q I).toSubmodule ≃ₗ[K] Module.Dual K ↥S₀ :=
  let Φ : ↥(Ideal.orthogonal Q I).toSubmodule →ₗ[K] Module.Dual K ↥S₀ :=
    { toFun := fun z ↦
        { toFun := fun x ↦ Q.metric x.1 z.1
          map_add' := fun x₁ x₂ ↦ by simp
          map_smul' := fun c x ↦ by simp }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun x ↦ by simp
      map_smul' := fun c z ↦ LinearMap.ext fun x ↦ by simp }
  have hcomp : IsCompl S₀ I.toSubmodule :=
    isCompl_of_orth_compl hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply Subtype.ext
    apply Q.metric_nondegenerate.2
    intro w
    have hw_sup : w ∈ S₀ ⊔ I.toSubmodule := by
      rw [hcomp.sup_eq_top]; trivial
    obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.mp hw_sup
    have hsz : Q.metric s z.1 = 0 := congrArg (fun f ↦ f ⟨s, hs⟩) hz
    have hiz : Q.metric i z.1 = 0 := (Ideal.mem_orthogonal.mp z.2) i hi
    rw [map_add, LinearMap.add_apply, hsz, hiz, add_zero]
  have hdim_Iperp :
      Module.finrank K ↥(Ideal.orthogonal Q I).toSubmodule =
        Module.finrank K L - Module.finrank K I.toSubmodule := by
    rw [Ideal.orthogonal_toSubmodule,
      LinearMap.BilinForm.finrank_orthogonal Q.metric_nondegenerate]
  have hdim_S₀ :
      Module.finrank K ↥S₀ = Module.finrank K L - Module.finrank K I.toSubmodule := by
    have hsum := finrank_add_finrank_of_isCompl hcomp
    omega
  have hdim_eq :
      Module.finrank K ↥(Ideal.orthogonal Q I).toSubmodule =
        Module.finrank K (Module.Dual K ↥S₀) := by
    rw [Subspace.dual_finrank_eq, hdim_Iperp, hdim_S₀]
  have hbij : Function.Bijective Φ := by
    refine ⟨hinj, ?_⟩
    have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hrange_dim :
        Module.finrank K (LinearMap.range Φ) =
          Module.finrank K (Module.Dual K ↥S₀) := by
      have hr := LinearMap.finrank_range_add_finrank_ker Φ
      rw [hker, finrank_bot, add_zero, hdim_eq] at hr
      exact hr
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hrange_dim
  LinearEquiv.ofBijective Φ hbij

@[simp]
theorem orthIdealPairingEquivDual_apply
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    {Hsub S₀ : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub)
    (hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule)
    (hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)
    (z : ↥(Ideal.orthogonal Q I).toSubmodule) (x : ↥S₀) :
    orthIdealPairingEquivDual hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup z x =
      Q.metric x.1 z.1 := by
  rfl

/-- Explicit Witt-shift linear map `ζ : S₀ →ₗ[K] I⊥` satisfying
`Q.metric x (ζ y) = -(2 : K)⁻¹ * Q.metric x y`. -/
noncomputable def isotropicShiftMap
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    {Hsub S₀ : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub)
    (hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule)
    (hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub) :
    ↥S₀ →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  let e := orthIdealPairingEquivDual hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup
  let ψ : ↥S₀ →ₗ[K] Module.Dual K ↥S₀ :=
    { toFun := fun y ↦
        { toFun := fun x ↦ -(2 : K)⁻¹ * Q.metric x.1 y.1
          map_add' := fun x₁ x₂ ↦ by simp [mul_add]
          map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ by simp [mul_add]
      map_smul' := fun c y ↦ LinearMap.ext fun x ↦ by simp [smul_eq_mul]; ring }
  e.symm.toLinearMap.comp ψ

theorem isotropicShiftMap_metric
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    {Hsub S₀ : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub)
    (hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule)
    (hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)
    (x y : ↥S₀) :
    Q.metric x.1
      (isotropicShiftMap hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup y).1 =
      -(2 : K)⁻¹ * Q.metric x.1 y.1 := by
  let e := orthIdealPairingEquivDual hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup
  rw [← orthIdealPairingEquivDual_apply hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup]
  change (e (e.symm _)) x = _
  rw [e.apply_symm_apply]
  rfl

/-- Given a complement `Hsub` of `I⊥` inside `I` and any complement `S₀` of `I⊥` inside `Hsub⊥`,
the Witt shift by `ζ : S₀ →ₗ[K] I⊥` produces an isotropic complement `S` of `I⊥` inside `Hsub⊥`
(and hence of `I` inside `L`). -/
theorem isotropicShiftOfOrthCompl
    [CharZero K]
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    (horth : Ideal.orthogonal Q I ≤ I)
    {Hsub S₀ : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub)
    (hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule)
    (hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub) :
    ∃ ζ : ↥S₀ →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule,
      let S := LinearMap.range
        (S₀.subtype + (Ideal.orthogonal Q I).toSubmodule.subtype.comp ζ)
      S ≤ Q.metric.orthogonal Hsub ∧
      Disjoint S (Ideal.orthogonal Q I).toSubmodule ∧
      S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub ∧
      IsCompl S I.toSubmodule ∧
      ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0 := by
  let ζ := isotropicShiftMap hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup
  refine ⟨ζ, ?_⟩
  let S := LinearMap.range (S₀.subtype + (Ideal.orthogonal Q I).toSubmodule.subtype.comp ζ)
  have hIperp_le : (Ideal.orthogonal Q I).toSubmodule ≤ Q.metric.orthogonal Hsub := by
    rw [Ideal.orthogonal_toSubmodule]
    exact LinearMap.BilinForm.orthogonal_le hH_le
  have hS_le : S ≤ Q.metric.orthogonal Hsub := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem _ (hS₀_le x.2) (hIperp_le (ζ x).2)
  have hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule := by
    rw [disjoint_iff_inf_le]
    rintro w ⟨⟨x, rfl⟩, hw⟩
    have hxI : x.1 ∈ (Ideal.orthogonal Q I).toSubmodule := by
      have hdiff : (x.1 + (ζ x).1) - (ζ x).1 ∈ (Ideal.orthogonal Q I).toSubmodule :=
        Submodule.sub_mem _ hw (ζ x).2
      simpa using hdiff
    have hx0 : x.1 = 0 := (Submodule.mem_bot K).mp (hS₀_disj.le_bot ⟨x.2, hxI⟩)
    have hx' : x = 0 := Subtype.ext hx0
    simp [hx']
  have hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub := by
    apply le_antisymm
    · exact sup_le hS_le hIperp_le
    · intro w hw
      have hw' : w ∈ S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule := by
        rw [hS₀_sup]; exact hw
      obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.mp hw'
      refine Submodule.mem_sup.mpr ⟨s + (ζ ⟨s, hs⟩).1, ⟨⟨s, hs⟩, rfl⟩,
        z - (ζ ⟨s, hs⟩).1, Submodule.sub_mem _ hz (ζ ⟨s, hs⟩).2, ?_⟩
      abel
  have hS_comp : IsCompl S I.toSubmodule :=
    isCompl_of_orth_compl hH_le hH_disj hH_sup hS_le hS_disj hS_sup
  have hS_iso : ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0 := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have h1 : Q.metric x.1 (ζ y).1 = -(2 : K)⁻¹ * Q.metric x.1 y.1 :=
      isotropicShiftMap_metric hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup x y
    have h2 : Q.metric (ζ x).1 y.1 = -(2 : K)⁻¹ * Q.metric x.1 y.1 := by
      rw [Q.metric_symm,
        isotropicShiftMap_metric hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup y x,
        Q.metric_symm y.1 x.1]
    have h3 : Q.metric (ζ x).1 (ζ y).1 = 0 :=
      (Ideal.mem_orthogonal.mp (ζ y).2) (ζ x).1 (horth (ζ x).2)
    simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.coe_comp,
      Function.comp_apply, map_add, h1, h2, h3, add_zero]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    calc Q.metric x.1 y.1 + -(2 : K)⁻¹ * Q.metric x.1 y.1 + -(2 : K)⁻¹ * Q.metric x.1 y.1
        = (1 - (2 : K)⁻¹ - (2 : K)⁻¹) * Q.metric x.1 y.1 := by ring
      _ = 0 := by field_simp; ring
  exact ⟨hS_le, hS_disj, hS_sup, hS_comp, hS_iso⟩

/-- Existence of a totally isotropic complement `S` of `I⊥` inside `Hsub⊥` (and hence of `I`
inside `L`) given any complement `Hsub` of `I⊥` inside `I`. -/
theorem exists_isotropic_compl_of_compl_ideal_orthogonal
    [CharZero K]
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    (horth : Ideal.orthogonal Q I ≤ I)
    {Hsub : Submodule K L}
    (hH_le : Hsub ≤ I.toSubmodule)
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule) :
    ∃ S : Submodule K L,
      S ≤ Q.metric.orthogonal Hsub ∧
      Disjoint S (Ideal.orthogonal Q I).toSubmodule ∧
      S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub ∧
      IsCompl S I.toSubmodule ∧
      ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0 := by
  let W := Q.metric.orthogonal Hsub
  have hIperp_le : (Ideal.orthogonal Q I).toSubmodule ≤ W := by
    rw [Ideal.orthogonal_toSubmodule]
    exact LinearMap.BilinForm.orthogonal_le hH_le
  let I' : Submodule K ↥W := (Ideal.orthogonal Q I).toSubmodule.comap W.subtype
  obtain ⟨S', hS'_comp⟩ := Submodule.exists_isCompl I'
  let S₀ : Submodule K L := S'.map W.subtype
  have hS₀_le : S₀ ≤ W := Submodule.map_subtype_le W S'
  have hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨⟨⟨x', hx'W⟩, hx'S, rfl⟩, hxI⟩
    have hx'I : (⟨x', hx'W⟩ : ↥W) ∈ I' := hxI
    have hx'0 : (⟨x', hx'W⟩ : ↥W) = 0 :=
      (Submodule.mem_bot K).mp (hS'_comp.symm.disjoint.le_bot ⟨hx'S, hx'I⟩)
    exact congrArg Subtype.val hx'0
  have hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = W := by
    apply le_antisymm
    · exact sup_le hS₀_le hIperp_le
    · intro w hwW
      have hw_top : (⟨w, hwW⟩ : ↥W) ∈ I' ⊔ S' := by
        rw [hS'_comp.sup_eq_top]; trivial
      obtain ⟨i, hi, s, hs, his⟩ := Submodule.mem_sup.mp hw_top
      have hsum : s.1 + i.1 = w := by
        rw [add_comm]
        exact congrArg Subtype.val his
      exact Submodule.mem_sup.mpr ⟨s.1, ⟨s, hs, rfl⟩, i.1, hi, hsum⟩
  obtain ⟨ζ, hζ⟩ := isotropicShiftOfOrthCompl horth hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup
  exact ⟨_, hζ⟩

/-- Given any direct-sum complement `S₀` of `I` in `L` when `I⊥ ≤ I`, setting
`Hsub := I ⊓ S₀⊥` yields a complement of `I⊥` in `I` such that `S₀` complements `I⊥` in
`Hsub⊥`. -/
theorem inf_orthogonal_isCompl_of_isCompl
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    (horth : Ideal.orthogonal Q I ≤ I)
    {S₀ : Submodule K L} (hS₀_comp : IsCompl S₀ I.toSubmodule) :
    let Hsub := I.toSubmodule ⊓ Q.metric.orthogonal S₀
    Hsub ≤ I.toSubmodule ∧
    Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule ∧
    Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule ∧
    S₀ ≤ Q.metric.orthogonal Hsub ∧
    Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule ∧
    S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub := by
  let Hsub := I.toSubmodule ⊓ Q.metric.orthogonal S₀
  have hH_le : Hsub ≤ I.toSubmodule := inf_le_left
  have hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule := by
    rw [disjoint_iff_inf_le]
    intro x ⟨⟨_, hxS⟩, hxI⟩
    apply Q.metric_nondegenerate.2
    intro z
    have hz : z ∈ S₀ ⊔ I.toSubmodule := by
      rw [hS₀_comp.sup_eq_top]; trivial
    obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.mp hz
    have hsx : Q.metric s x = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hxS) s hs
    have hix : Q.metric i x = 0 := (Ideal.mem_orthogonal.mp hxI) i hi
    rw [map_add, LinearMap.add_apply, hsx, hix, add_zero]
  have hS₀perp_sup_I : Q.metric.orthogonal S₀ ⊔ I.toSubmodule = ⊤ := by
    rw [← LinearMap.BilinForm.orthogonal_bot (B := Q.metric)]
    have hbot :
        Q.metric.orthogonal (Q.metric.orthogonal S₀ ⊔ I.toSubmodule) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hzS : z ∈ S₀ := by
        rw [← LinearMap.BilinForm.orthogonal_orthogonal Q.metric_nondegenerate Q.metric_isRefl S₀]
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro y hy
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hz) y (Submodule.mem_sup_left hy)
      have hzI : z ∈ I.toSubmodule := by
        apply horth
        rw [Ideal.mem_orthogonal]
        intro y hy
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hz) y (Submodule.mem_sup_right hy)
      exact hS₀_comp.disjoint.le_bot ⟨hzS, hzI⟩
    rw [← hbot, LinearMap.BilinForm.orthogonal_orthogonal Q.metric_nondegenerate Q.metric_isRefl]
  have hdim_sum := finrank_add_finrank_of_isCompl hS₀_comp
  have hdim_S₀perp :
      Module.finrank K (Q.metric.orthogonal S₀) = Module.finrank K I.toSubmodule := by
    rw [LinearMap.BilinForm.finrank_orthogonal Q.metric_nondegenerate]
    omega
  have hdim_Iperp :
      Module.finrank K (Ideal.orthogonal Q I).toSubmodule = Module.finrank K S₀ := by
    rw [Ideal.orthogonal_toSubmodule,
      LinearMap.BilinForm.finrank_orthogonal Q.metric_nondegenerate]
    omega
  have hdim_H :
      Module.finrank K Hsub + Module.finrank K (Ideal.orthogonal Q I).toSubmodule =
        Module.finrank K I.toSubmodule := by
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
      (Q.metric.orthogonal S₀) I.toSubmodule
    rw [hS₀perp_sup_I, finrank_top, hdim_S₀perp, inf_comm] at hsup_inf
    change Module.finrank K L + Module.finrank K Hsub =
      Module.finrank K I.toSubmodule + Module.finrank K I.toSubmodule at hsup_inf
    omega
  have hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule := by
    refine Submodule.eq_of_le_of_finrank_eq
      (sup_le hH_le (Ideal.toSubmodule_le_toSubmodule.mpr horth)) ?_
    have hdisj_dim :
        Module.finrank K ↥(Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule) =
          Module.finrank K Hsub + Module.finrank K (Ideal.orthogonal Q I).toSubmodule := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Hsub (Ideal.orthogonal Q I).toSubmodule
      rw [hH_disj.eq_bot, finrank_bot, add_zero] at h
      exact h
    rw [hdisj_dim, hdim_H]
  have hS₀_le : S₀ ≤ Q.metric.orthogonal Hsub := by
    calc S₀ ≤ Q.metric.orthogonal (Q.metric.orthogonal S₀) :=
          LinearMap.BilinForm.le_orthogonal_orthogonal Q.metric_isRefl
      _ ≤ Q.metric.orthogonal Hsub :=
          LinearMap.BilinForm.orthogonal_le inf_le_right
  have hS₀_disj : Disjoint S₀ (Ideal.orthogonal Q I).toSubmodule :=
    hS₀_comp.disjoint.mono_right (Ideal.toSubmodule_le_toSubmodule.mpr horth)
  have hS₀_sup : S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub := by
    have hIperp_le : (Ideal.orthogonal Q I).toSubmodule ≤ Q.metric.orthogonal Hsub := by
      rw [Ideal.orthogonal_toSubmodule]
      exact LinearMap.BilinForm.orthogonal_le hH_le
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hS₀_le hIperp_le) ?_
    have hdisj_dim :
        Module.finrank K ↥(S₀ ⊔ (Ideal.orthogonal Q I).toSubmodule) =
          Module.finrank K S₀ + Module.finrank K (Ideal.orthogonal Q I).toSubmodule := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Ideal.orthogonal Q I).toSubmodule
      rw [hS₀_disj.eq_bot, finrank_bot, add_zero] at h
      exact h
    rw [hdisj_dim, LinearMap.BilinForm.finrank_orthogonal Q.metric_nondegenerate]
    omega
  exact ⟨hH_le, hH_disj, hH_sup, hS₀_le, hS₀_disj, hS₀_sup⟩

/-- Given any complement `S₀` of `I` in `L` when `I⊥ ≤ I`, there exist a nondegenerate
complement `Hsub := I ⊓ S₀⊥` of `I⊥` in `I` and a Witt-shift map `ζ : S₀ →ₗ[K] I⊥` whose
graph `S` is totally isotropic and complements `I⊥` inside `Hsub⊥` (and `I` inside `L`). -/
theorem exists_isotropic_shift_from_isCompl
    [CharZero K]
    {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra}
    (horth : Ideal.orthogonal Q I ≤ I)
    {S₀ : Submodule K L} (hS₀_comp : IsCompl S₀ I.toSubmodule) :
    ∃ (Hsub : Submodule K L) (ζ : ↥S₀ →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule),
      Hsub ≤ I.toSubmodule ∧
      Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule ∧
      Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule ∧
      IsCompl Hsub (Q.metric.orthogonal Hsub) ∧
      let S := LinearMap.range
        (S₀.subtype + (Ideal.orthogonal Q I).toSubmodule.subtype.comp ζ)
      S ≤ Q.metric.orthogonal Hsub ∧
      Disjoint S (Ideal.orthogonal Q I).toSubmodule ∧
      S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub ∧
      IsCompl S I.toSubmodule ∧
      ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0 := by
  let Hsub := I.toSubmodule ⊓ Q.metric.orthogonal S₀
  obtain ⟨hH_le, hH_disj, hH_sup, hS₀_le, hS₀_disj, hS₀_sup⟩ :=
    inf_orthogonal_isCompl_of_isCompl horth hS₀_comp
  have hH_comp := isCompl_orthogonal_of_compl_ideal_orthogonal hH_le hH_disj hH_sup
  obtain ⟨ζ, hζ⟩ :=
    isotropicShiftOfOrthCompl horth hH_le hH_disj hH_sup hS₀_le hS₀_disj hS₀_sup
  exact ⟨Hsub, ζ, hH_le, hH_disj, hH_sup, hH_comp, hζ⟩

end WittShift

end Papers.arxiv_2409_04546
