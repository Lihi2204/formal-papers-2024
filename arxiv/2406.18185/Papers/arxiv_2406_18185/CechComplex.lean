module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Papers.arxiv_2406_18185.KoszulSystem

import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Algebraic Čech Complex and Direct Limit of Koszul Co-Complexes

This module formalizes the algebraic Čech complex `\check{C}_x(M)` and its colimit identification
`\varinjlim_{n ≥ 1} K^•(x^(n); M) ≅ \check{C}_x(M)` and
`\varinjlim_{n ≥ 1} H^i(x^(n); M) ≃ₗ[R] \check{H}^i_x(M)` from Section 2 ((B)) of
Peter Schenzel, *A note on Deligne's formula* (`arXiv:2406.18185`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.prodSeq`, `Papers.arxiv_2406_18185.eraseSubset`,
  `Papers.arxiv_2406_18185.locOfDvd`, `Papers.arxiv_2406_18185.locMulLeft`,
  `Papers.arxiv_2406_18185.locMulRight`: subset products and canonical localization transition
  maps `M_a →ₗ[R] M_b` for `a ∣ b`.
* `Papers.arxiv_2406_18185.cechTerm`, `Papers.arxiv_2406_18185.cechDifferential`,
  `Papers.arxiv_2406_18185.cechComplex`, `Papers.arxiv_2406_18185.cechCohomology`: the
  algebraic Čech complex `\check{C}_x(M)` and its cohomology `\check{H}^i_x(M)`.
* `Papers.arxiv_2406_18185.koszulCocomplexToCech`, `Papers.arxiv_2406_18185.cechCocone`,
  `Papers.arxiv_2406_18185.isColimitCechCocone`,
  `Papers.arxiv_2406_18185.isColimitCechCohomologyCocone`,
  `Papers.arxiv_2406_18185.koszulCohomologyDirectLimitEquivCech`: colimit identifications
  `\varinjlim_{n ≥ 1} K^•(x^(n); M) ≅ \check{C}_x(M)` and
  `\varinjlim_{n ≥ 1} H^i(x^(n); M) ≃ₗ[R] \check{H}^i_x(M)`.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`), Section 2 (B)
(lines 262–271):
* Čech complex `\check{C}_x(M)` and Čech cohomology `\check{H}^i_x(M)`: `cechComplex`,
  `cechCohomology`.
* Direct-limit identifications `\varinjlim K^•(x^(n); M) ≅ \check{C}_x(M)` and
  `\varinjlim H^i(x^(n); M) ≃ₗ[R] \check{H}^i_x(M)`: `isColimitCechCocone`,
  `isColimitCechCohomologyCocone`, `koszulCohomologyDirectLimitEquivCech`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory Opposite Limits TauCeti

universe u v

section LocalizationHelpers

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The product `∏ j ∈ s, x j` associated to a `p`-element subset `s` of `Fin k`. -/
def prodSeq (x : Fin k → R) {p : ℕ} (s : Set.powersetCard (Fin k) p) : R :=
  ∏ j ∈ s.1, x j

/-- Definitional expansion of `prodSeq`. -/
theorem prodSeq_def (x : Fin k → R) {p : ℕ} (s : Set.powersetCard (Fin k) p) :
    prodSeq x s = ∏ j ∈ s.1, x j := by
  rfl

@[simp]
theorem prodSeq_empty (x : Fin k → R) (s : Set.powersetCard (Fin k) 0) :
    prodSeq x s = 1 := by
  have hs : s.1 = ∅ := Finset.card_eq_zero.mp s.2
  simp [prodSeq_def, hs]

private theorem isUnit_algebraMap_of_dvd {a b : R} (hdvd : a ∣ b) (M : Type v)
    [AddCommGroup M] [Module R M] (s : Submonoid.powers a) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (.powers b) M)) s.1) := by
  rcases s with ⟨_, n, rfl⟩
  rcases hdvd with ⟨c, rfl⟩
  have hunit : IsUnit (algebraMap R (Module.End R (LocalizedModule (.powers (a * c)) M))
      ((a * c) ^ n)) :=
    (localizedModuleIsLocalizedModule (.powers (a * c)) (M := M)).map_units
      (⟨(a * c) ^ n, n, rfl⟩ : Submonoid.powers (a * c))
  rw [mul_pow, map_mul] at hunit
  have hcomm : Commute (algebraMap R (Module.End R (LocalizedModule (.powers (a * c)) M)) (a ^ n))
      (algebraMap R (Module.End R (LocalizedModule (.powers (a * c)) M)) (c ^ n)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm (a ^ n)]
  exact (hcomm.isUnit_mul_iff.mp hunit).1

/-- Canonical localization map `M_a →ₗ[R] M_b` whenever `a ∣ b` (so `a` becomes a unit in `M_b`). -/
def locOfDvd {a b : R} (hdvd : a ∣ b) (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers a) M →ₗ[R] LocalizedModule (.powers b) M :=
  LocalizedModule.lift (.powers a) (LocalizedModule.mkLinearMap (.powers b) M)
    (isUnit_algebraMap_of_dvd hdvd M)

@[simp]
theorem locOfDvd_mk_one {a b : R} (hdvd : a ∣ b) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) :
    locOfDvd hdvd M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  simp [locOfDvd]

private theorem smul_pow_mk_pow (a : R) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    a ^ n • LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) =
      LocalizedModule.mk m 1 := by
  rw [LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) m

/-- Explicit fraction formula for `locOfDvd` whenever `b = a * c`. -/
theorem locOfDvd_mk_pow_of_mul {a b c : R} (hc : b = a * c) (M : Type v) [AddCommGroup M]
    [Module R M] (m : M) (n : ℕ) :
    locOfDvd ⟨c, hc⟩ M (LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) =
      LocalizedModule.mk (c ^ n • m) (⟨b ^ n, n, rfl⟩ : Submonoid.powers b) := by
  rw [← sub_eq_zero]
  apply LocalizedModule.eq_zero_of_smul_eq_zero (b ^ n) (⟨n, rfl⟩ : b ^ n ∈ Submonoid.powers b)
  rw [smul_sub, ← map_smul]
  have h1 : b ^ n • LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) =
      LocalizedModule.mk (c ^ n • m) 1 := by
    have hbn : b ^ n = c ^ n * a ^ n := by rw [hc, mul_pow, mul_comm]
    rw [hbn, mul_smul, smul_pow_mk_pow, LocalizedModule.smul'_mk]
  rw [h1, locOfDvd_mk_one, smul_pow_mk_pow, sub_self]

@[simp]
theorem locOfDvd_mk_pow {a b : R} (hdvd : a ∣ b) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    locOfDvd hdvd M (LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) =
      LocalizedModule.mk (hdvd.choose ^ n • m) (⟨b ^ n, n, rfl⟩ : Submonoid.powers b) :=
  locOfDvd_mk_pow_of_mul hdvd.choose_spec M m n

theorem locOfDvd_comp_mkLinearMap {a b : R} (hdvd : a ∣ b) (M : Type v)
    [AddCommGroup M] [Module R M] :
    locOfDvd hdvd M ∘ₗ LocalizedModule.mkLinearMap (.powers a) M =
      LocalizedModule.mkLinearMap (.powers b) M :=
  LocalizedModule.lift_comp (.powers a) _ _

@[simp]
theorem locOfDvd_self (a : R) (M : Type v) [AddCommGroup M] [Module R M] :
    locOfDvd (dvd_refl a) M = LinearMap.id :=
  LocalizedModule.lift_unique (.powers a) (LocalizedModule.mkLinearMap (.powers a) M)
    (isUnit_algebraMap_of_dvd (dvd_refl a) M) LinearMap.id rfl

@[simp]
theorem locOfDvd_comp {a b c : R} (hab : a ∣ b) (hbc : b ∣ c) (M : Type v)
    [AddCommGroup M] [Module R M] :
    locOfDvd hbc M ∘ₗ locOfDvd hab M = locOfDvd (hab.trans hbc) M := by
  symm
  refine LocalizedModule.lift_unique (.powers a) (LocalizedModule.mkLinearMap (.powers c) M)
    (isUnit_algebraMap_of_dvd (hab.trans hbc) M) (locOfDvd hbc M ∘ₗ locOfDvd hab M) ?_
  rw [LinearMap.comp_assoc, locOfDvd_comp_mkLinearMap, locOfDvd_comp_mkLinearMap]

/-- Canonical localization map `M_a →ₗ[R] M_{a * b}` sending `m / a^n ↦ (b^n • m) / (a * b)^n`. -/
def locMulLeft (a b : R) (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers a) M →ₗ[R] LocalizedModule (.powers (a * b)) M :=
  locOfDvd (dvd_mul_right a b) M

/-- Canonical localization map `M_b →ₗ[R] M_{a * b}` sending `m / b^n ↦ (a^n • m) / (a * b)^n`. -/
def locMulRight (a b : R) (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers b) M →ₗ[R] LocalizedModule (.powers (a * b)) M :=
  locOfDvd (dvd_mul_left b a) M

@[simp]
theorem locMulLeft_mk_one (a b : R) (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    locMulLeft a b M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 :=
  locOfDvd_mk_one _ M m

@[simp]
theorem locMulRight_mk_one (a b : R) (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    locMulRight a b M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 :=
  locOfDvd_mk_one _ M m

@[simp]
theorem locMulLeft_mk_pow (a b : R) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    locMulLeft a b M (LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) =
      LocalizedModule.mk (b ^ n • m) (⟨(a * b) ^ n, n, rfl⟩ : Submonoid.powers (a * b)) :=
  locOfDvd_mk_pow_of_mul rfl M m n

@[simp]
theorem locMulRight_mk_pow (a b : R) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    locMulRight a b M (LocalizedModule.mk m (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)) =
      LocalizedModule.mk (a ^ n • m) (⟨(a * b) ^ n, n, rfl⟩ : Submonoid.powers (a * b)) :=
  locOfDvd_mk_pow_of_mul (mul_comm a b) M m n

theorem locOfDvd_natural {a b : R} (hdvd : a ∣ b) {M₁ M₂ : Type v}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂) :
    locOfDvd hdvd M₂ ∘ₗ
        IsLocalizedModule.map (.powers a) (LocalizedModule.mkLinearMap (.powers a) M₁)
          (LocalizedModule.mkLinearMap (.powers a) M₂) f =
      IsLocalizedModule.map (.powers b) (LocalizedModule.mkLinearMap (.powers b) M₁)
        (LocalizedModule.mkLinearMap (.powers b) M₂) f ∘ₗ locOfDvd hdvd M₁ := by
  have h1 : (locOfDvd hdvd M₂ ∘ₗ
      IsLocalizedModule.map (.powers a) (LocalizedModule.mkLinearMap (.powers a) M₁)
        (LocalizedModule.mkLinearMap (.powers a) M₂) f) ∘ₗ
      LocalizedModule.mkLinearMap (.powers a) M₁ =
      LocalizedModule.mkLinearMap (.powers b) M₂ ∘ₗ f := by
    ext m
    simp only [LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply]
    change locOfDvd hdvd M₂
      (IsLocalizedModule.map (.powers a) (LocalizedModule.mkLinearMap (.powers a) M₁)
        (LocalizedModule.mkLinearMap (.powers a) M₂) f
        (LocalizedModule.mkLinearMap (.powers a) M₁ m)) = _
    rw [IsLocalizedModule.map_apply, LocalizedModule.mkLinearMap_apply, locOfDvd_mk_one]
  have h2 : (IsLocalizedModule.map (.powers b) (LocalizedModule.mkLinearMap (.powers b) M₁)
      (LocalizedModule.mkLinearMap (.powers b) M₂) f ∘ₗ locOfDvd hdvd M₁) ∘ₗ
      LocalizedModule.mkLinearMap (.powers a) M₁ =
      LocalizedModule.mkLinearMap (.powers b) M₂ ∘ₗ f := by
    ext m
    simp only [LinearMap.comp_apply, LocalizedModule.mkLinearMap_apply, locOfDvd_mk_one]
    change IsLocalizedModule.map (.powers b) (LocalizedModule.mkLinearMap (.powers b) M₁)
        (LocalizedModule.mkLinearMap (.powers b) M₂) f
        (LocalizedModule.mkLinearMap (.powers b) M₁ m) = _
    rw [IsLocalizedModule.map_apply, LocalizedModule.mkLinearMap_apply]
  have hu := isUnit_algebraMap_of_dvd hdvd M₂
  rw [← LocalizedModule.lift_unique (.powers a) (LocalizedModule.mkLinearMap (.powers b) M₂ ∘ₗ f)
      hu _ h1,
    ← LocalizedModule.lift_unique (.powers a) (LocalizedModule.mkLinearMap (.powers b) M₂ ∘ₗ f)
      hu _ h2]

/-- Erase an element `j ∈ t` from a `(p + 1)`-element subset `t` of `Fin k`. -/
def eraseSubset {p : ℕ} (t : Set.powersetCard (Fin k) (p + 1)) (j : Fin k)
    (hj : j ∈ t.1) : Set.powersetCard (Fin k) p :=
  Set.powersetCard.ofCard (s := t.1.erase j)
    (by simp [Finset.card_erase_of_mem hj, Set.powersetCard.card_eq])

/-- Divisibility of subset products after erasing one index `j ∈ t`. -/
theorem prodSeq_erase_dvd (x : Fin k → R) {p : ℕ}
    (t : Set.powersetCard (Fin k) (p + 1)) (j : Fin k) (hj : j ∈ t.1) :
    prodSeq x (eraseSubset t j hj) ∣ prodSeq x t := by
  refine ⟨x j, ?_⟩
  simp only [prodSeq_def, eraseSubset, Set.powersetCard.val_ofCard]
  rw [mul_comm, Finset.mul_prod_erase t.1 x hj]

private theorem prodSeq_erase_mul (x : Fin k → R) {p : ℕ}
    (t : Set.powersetCard (Fin k) (p + 1)) (j : Fin k) (hj : j ∈ t.1) :
    prodSeq x t = prodSeq x (eraseSubset t j hj) * x j := by
  simp only [prodSeq_def, eraseSubset, Set.powersetCard.val_ofCard]
  rw [mul_comm, Finset.mul_prod_erase t.1 x hj]

end LocalizationHelpers

/-! ### Algebraic Čech Complex and Colimit Identification ((B)) -/

section CechComplex

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The `p`-th term `\bigoplus_{|s| = p} M_{x_s}` of the algebraic Čech complex `\check{C}_x(M)`. -/
@[expose] def cechTerm (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    Type (max u v) :=
  ∀ s : Set.powersetCard (Fin k) p, LocalizedModule (.powers (prodSeq x s)) M

@[ext]
theorem cechTerm_ext {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M] {p : ℕ}
    {f g : cechTerm x M p} (h : ∀ s, f s = g s) : f = g :=
  funext h

instance instAddCommGroupCechTerm (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (p : ℕ) : AddCommGroup (cechTerm x M p) :=
  inferInstanceAs (AddCommGroup (∀ s : Set.powersetCard (Fin k) p,
    LocalizedModule (.powers (prodSeq x s)) M))

instance instModuleCechTerm (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (p : ℕ) : Module R (cechTerm x M p) :=
  inferInstanceAs (Module R (∀ s : Set.powersetCard (Fin k) p,
    LocalizedModule (.powers (prodSeq x s)) M))

@[simp]
theorem cechTerm_zero_apply {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M] {p : ℕ}
    (s : Set.powersetCard (Fin k) p) : (0 : cechTerm x M p) s = 0 := by
  rfl

@[simp]
theorem cechTerm_add_apply {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M] {p : ℕ}
    (f g : cechTerm x M p) (s : Set.powersetCard (Fin k) p) :
    (f + g) s = f s + g s := by
  rfl

@[simp]
theorem cechTerm_sub_apply {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M] {p : ℕ}
    (f g : cechTerm x M p) (s : Set.powersetCard (Fin k) p) :
    (f - g) s = f s - g s := by
  rfl

@[simp]
theorem cechTerm_neg_apply {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M] {p : ℕ}
    (f : cechTerm x M p) (s : Set.powersetCard (Fin k) p) :
    (-f) s = -f s := by
  rfl

@[simp]
theorem cechTerm_smul_apply {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M] {p : ℕ}
    (r : R) (f : cechTerm x M p) (s : Set.powersetCard (Fin k) p) :
    (r • f) s = r • f s := by
  rfl

/-- The Čech coboundary `d^p : cechTerm x M p →ₗ[R] cechTerm x M (p + 1)`. -/
def cechDifferential (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    cechTerm x M p →ₗ[R] cechTerm x M (p + 1) where
  toFun f t :=
    ∑ j ∈ t.1.attach,
      ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M (f (eraseSubset t j.1 j.2))
  map_add' f g := by
    ext t
    change ∑ j ∈ t.1.attach, ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M ((f + g) (eraseSubset t j.1 j.2)) =
      (∑ j ∈ t.1.attach, ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M (f (eraseSubset t j.1 j.2))) +
      (∑ j ∈ t.1.attach, ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M (g (eraseSubset t j.1 j.2)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let a : LocalizedModule (.powers (prodSeq x (eraseSubset t j.1 j.2))) M :=
      f (eraseSubset t j.1 j.2)
    let b : LocalizedModule (.powers (prodSeq x (eraseSubset t j.1 j.2))) M :=
      g (eraseSubset t j.1 j.2)
    change ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M (a + b) =
      ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M a +
      ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M b
    rw [map_add, Units.smul_def, Units.smul_def, Units.smul_def, zsmul_add]
  map_smul' r f := by
    ext t
    change ∑ j ∈ t.1.attach, ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M ((r • f) (eraseSubset t j.1 j.2)) =
      r • ∑ j ∈ t.1.attach, ExteriorAlgebra.basisEraseSign j.1 t.1 •
        locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M (f (eraseSubset t j.1 j.2))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cechTerm_smul_apply, map_smul, smul_comm (ExteriorAlgebra.basisEraseSign _ _)]

@[simp]
theorem cechDifferential_apply (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (p : ℕ) (f : cechTerm x M p) (t : Set.powersetCard (Fin k) (p + 1)) :
    cechDifferential x M p f t =
      ∑ j ∈ t.1.attach,
        ExteriorAlgebra.basisEraseSign j.1 t.1 •
          locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M (f (eraseSubset t j.1 j.2)) := by
  rfl

private def cochainHom {x : Fin k → R} {M : Type u} [AddCommGroup M] [Module R M] {n p : ℕ}
    (g : (koszulCocomplex x n M).X p) : ⋀[R]^p (Fin k → R) →ₗ[R] M :=
  g.hom

private theorem cochainHom_add {x : Fin k → R} {M : Type u} [AddCommGroup M] [Module R M] {n p : ℕ}
    (g₁ g₂ : (koszulCocomplex x n M).X p) :
    cochainHom (g₁ + g₂) = cochainHom g₁ + cochainHom g₂ := by
  rfl

private theorem cochainHom_smul {x : Fin k → R} {M : Type u} [AddCommGroup M] [Module R M]
    {n p : ℕ} (r : R) (g : (koszulCocomplex x n M).X p) :
    cochainHom (r • g) = r • cochainHom g := by
  rfl

/-- Evaluation of a Koszul cochain `g : K_p(x^(n)) ⟶ M` at the exterior basis vector `e_s`
maps into `M_{x_s}` by dividing by `(prodSeq x s)^n`. -/
def koszulToCechTerm (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n p : ℕ) :
    ((koszulCocomplex x n M).X p : Type u) →ₗ[R] cechTerm x M p where
  toFun g s :=
    LocalizedModule.mk
      (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p s))
      (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s))
  map_add' g₁ g₂ := by
    ext s
    change LocalizedModule.mk
        (cochainHom (g₁ + g₂) ((Pi.basisFun R (Fin k)).exteriorPower p s)) _ =
      LocalizedModule.mk (cochainHom g₁ ((Pi.basisFun R (Fin k)).exteriorPower p s)) _ +
        LocalizedModule.mk (cochainHom g₂ ((Pi.basisFun R (Fin k)).exteriorPower p s)) _
    rw [cochainHom_add, LinearMap.add_apply, LocalizedModule.mk_add_mk, ← smul_add]
    exact (LocalizedModule.mk_cancel_common_left
      (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s))
      (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s)) _).symm
  map_smul' r g := by
    ext s
    rw [RingHom.id_apply]
    change LocalizedModule.mk
        (cochainHom (r • g) ((Pi.basisFun R (Fin k)).exteriorPower p s))
        (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s)) =
      r • LocalizedModule.mk
        (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p s))
        (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s))
    rw [cochainHom_smul, LinearMap.smul_apply, LocalizedModule.smul'_mk]

@[simp]
theorem koszulToCechTerm_apply (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n p : ℕ) (g : (koszulCocomplex x n M).X p) (s : Set.powersetCard (Fin k) p) :
    koszulToCechTerm x M n p g s =
      LocalizedModule.mk
        (g.hom ((Pi.basisFun R (Fin k)).exteriorPower p s))
        (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s)) := by
  rfl

private theorem exteriorPower_map_powTransition_basis (x : Fin k → R) {n m : ℕ} (h : n ≤ m)
    (p : ℕ) (s : Set.powersetCard (Fin k) p) :
    exteriorPower.map p (powTransitionLinearMap x h)
        ((Pi.basisFun R (Fin k)).exteriorPower p s) =
      prodSeq x s ^ (m - n) • (Pi.basisFun R (Fin k)).exteriorPower p s := by
  let b := Pi.basisFun R (Fin k)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  have hcomp : powTransitionLinearMap x h ∘ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
      fun i ↦ x (Set.powersetCard.ofFinEmbEquiv.symm s i) ^ (m - n) •
        b (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
    ext i j
    simp only [Function.comp_apply, powTransitionLinearMap_apply, Pi.smul_apply, smul_eq_mul, b,
      Pi.basisFun_apply, Pi.single_apply]
    split_ifs with hj
    · subst hj; ring
    · ring
  rw [hcomp, AlternatingMap.map_smul_univ]
  congr 1
  rw [prodSeq_def, ← Finset.prod_pow]
  let e : Fin p ↪o Fin k := Set.powersetCard.ofFinEmbEquiv.symm s
  have hrange : Finset.image e Finset.univ = s.1 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s.1 s.2 i
    · intro hj
      exact ⟨(s.1.orderIsoOfFin s.2).symm ⟨j, hj⟩,
        congrArg Subtype.val ((s.1.orderIsoOfFin s.2).apply_symm_apply ⟨j, hj⟩)⟩
  rw [← hrange, Finset.prod_image (fun a _ b _ hab ↦ e.injective hab)]

private theorem koszulCocomplexMap_f_apply (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] {n m : ℕ} (h : n ≤ m) (p : ℕ) (g : (koszulCocomplex x n M).X p)
    (v : ⋀[R]^p (Fin k → R)) :
    cochainHom (((koszulCocomplexMap x M h).f p) g) v =
      cochainHom g (exteriorPower.map p (powTransitionLinearMap x h) v) := by
  have hlin := TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply R (ModuleCat.of R M)
    (koszulRingTransition x h).op p g
  let φ : (koszulComplex (Fintype.linearCombination R (powSeq x m))).X p ⟶ ModuleCat.of R M :=
    ((koszulCocomplexMap x M h).f p) g
  let g' : (koszulComplex (Fintype.linearCombination R (powSeq x n))).X p ⟶ ModuleCat.of R M := g
  have hlin' : φ = (koszulRingTransition x h).f p ≫ g' := hlin
  change φ.hom v = g'.hom (exteriorPower.map p (powTransitionLinearMap x h) v)
  rw [hlin']
  change g'.hom (((koszulRingTransition x h).f p).hom v) =
    g'.hom (exteriorPower.map p (powTransitionLinearMap x h) v)
  have hf : ((koszulRingTransition x h).f p).hom v =
      exteriorPower.map p (powTransitionLinearMap x h) v := by
    rw [koszulRingTransition_def, koszulComplex.map_f]
    rfl
  rw [hf]

private theorem koszulToCechTerm_natural (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] {n m : ℕ} (h : n ≤ m) (p : ℕ) (g : (koszulCocomplex x n M).X p) :
    koszulToCechTerm x M m p (((koszulCocomplexMap x M h).f p) g) =
      koszulToCechTerm x M n p g := by
  ext s
  change LocalizedModule.mk (cochainHom (((koszulCocomplexMap x M h).f p) g)
      ((Pi.basisFun R (Fin k)).exteriorPower p s)) _ =
    LocalizedModule.mk (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p s)) _
  rw [koszulCocomplexMap_f_apply, exteriorPower_map_powTransition_basis, LinearMap.map_smul]
  have hpow : (⟨prodSeq x s ^ m, m, rfl⟩ : Submonoid.powers (prodSeq x s)) =
      ⟨prodSeq x s ^ (m - n), m - n, rfl⟩ * ⟨prodSeq x s ^ n, n, rfl⟩ := by
    apply Subtype.ext
    change prodSeq x s ^ m = prodSeq x s ^ (m - n) * prodSeq x s ^ n
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow]
  exact LocalizedModule.mk_cancel_common_left
    (⟨prodSeq x s ^ (m - n), m - n, rfl⟩ : Submonoid.powers (prodSeq x s))
    (⟨prodSeq x s ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x s)) _

private theorem koszulDifferential_powSeq_basis (x : Fin k → R) (n p : ℕ)
    (t : Set.powersetCard (Fin k) (p + 1)) :
    koszulDifferential (Fintype.linearCombination R (powSeq x n)) p
        ((Pi.basisFun R (Fin k)).exteriorPower (p + 1) t) =
      ∑ j ∈ t.1.attach,
        (x j.1 ^ n) • (ExteriorAlgebra.basisEraseSign j.1 t.1 •
          (Pi.basisFun R (Fin k)).exteriorPower p (eraseSubset t j.1 j.2)) := by
  let b := Pi.basisFun R (Fin k)
  rw [b.koszulDifferential_eq_sum]
  have hval : ∀ j : Fin k, Fintype.linearCombination R (powSeq x n) (b j) = x j ^ n := by
    intro j
    simp [b, Pi.basisFun_apply]
  simp_rw [hval]
  rw [← Finset.sum_subset (Finset.subset_univ t.1)]
  · rw [← Finset.sum_attach t.1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem j.2]
    rfl
  · intro j _ hj
    rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem hj, smul_zero]

private theorem units_zsmul_mk {a : R} {M : Type u} [AddCommGroup M] [Module R M]
    (c : ℤˣ) (m : M) (r : Submonoid.powers a) :
    c • LocalizedModule.mk m r = LocalizedModule.mk (c • m) r := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · simp
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, Units.smul_def,
      Units.val_neg, Units.val_one, neg_smul, one_smul]
    rw [neg_eq_iff_add_eq_zero, LocalizedModule.mk_add_mk, ← smul_add, add_neg_cancel, smul_zero,
      LocalizedModule.zero_mk]

private theorem koszulToCechTerm_comm (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n p : ℕ) (g : (koszulCocomplex x n M).X p) :
    cechDifferential x M p (koszulToCechTerm x M n p g) =
      koszulToCechTerm x M n (p + 1) (((koszulCocomplex x n M).d p (p + 1)) g) := by
  ext t
  simp only [cechDifferential_apply]
  change ∑ j ∈ t.1.attach, ExteriorAlgebra.basisEraseSign j.1 t.1 •
      locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M
        (LocalizedModule.mk
          (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p (eraseSubset t j.1 j.2)))
          (⟨prodSeq x (eraseSubset t j.1 j.2) ^ n, n, rfl⟩ :
            Submonoid.powers (prodSeq x (eraseSubset t j.1 j.2)))) =
    LocalizedModule.mk
      (cochainHom (((koszulCocomplex x n M).d p (p + 1)) g)
        ((Pi.basisFun R (Fin k)).exteriorPower (p + 1) t))
      (⟨prodSeq x t ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x t))
  have hd_raw := TauCeti.ChainComplex.linearYonedaObj_d_apply
    (X := koszulComplex (Fintype.linearCombination R (powSeq x n))) (k := R) (Y := ModuleCat.of R M)
    p (p + 1) g
  have hd : cochainHom (((koszulCocomplex x n M).d p (p + 1)) g)
      ((Pi.basisFun R (Fin k)).exteriorPower (p + 1) t) =
      ∑ j ∈ t.1.attach,
        (x j.1 ^ n) • (ExteriorAlgebra.basisEraseSign j.1 t.1 •
          (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p (eraseSubset t j.1 j.2)))) := by
    let φ : (koszulComplex (Fintype.linearCombination R (powSeq x n))).X (p + 1) ⟶
        ModuleCat.of R M :=
      ((koszulCocomplex x n M).d p (p + 1)) g
    let g' : (koszulComplex (Fintype.linearCombination R (powSeq x n))).X p ⟶
        ModuleCat.of R M :=
      g
    have hd_raw' :
        φ = (koszulComplex (Fintype.linearCombination R (powSeq x n))).d (p + 1) p ≫ g' :=
      hd_raw
    change φ.hom ((Pi.basisFun R (Fin k)).exteriorPower (p + 1) t) = _
    rw [hd_raw']
    change g'.hom (((koszulComplex (Fintype.linearCombination R (powSeq x n))).d (p + 1) p).hom
      ((Pi.basisFun R (Fin k)).exteriorPower (p + 1) t)) = _
    rw [koszulComplex_d_apply]
    change (cochainHom g) (koszulDifferential (Fintype.linearCombination R (powSeq x n)) p
      ((Pi.basisFun R (Fin k)).exteriorPower (p + 1) t)) = _
    rw [koszulDifferential_powSeq_basis, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_zsmul_unit]
  rw [hd]
  have hmk_sum : ∀ (s : Finset { j // j ∈ t.1 }) (F : { j // j ∈ t.1 } → M),
      LocalizedModule.mk (∑ j ∈ s, F j)
          (⟨prodSeq x t ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x t)) =
        ∑ j ∈ s, LocalizedModule.mk (F j)
          (⟨prodSeq x t ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x t)) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, LocalizedModule.mk_add_mk, ← smul_add]
      exact (LocalizedModule.mk_cancel_common_left
        (⟨prodSeq x t ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x t))
        (⟨prodSeq x t ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x t)) _).symm
  rw [hmk_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hloc : locOfDvd (prodSeq_erase_dvd x t j.1 j.2) M
      (LocalizedModule.mk
        (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p (eraseSubset t j.1 j.2)))
        (⟨prodSeq x (eraseSubset t j.1 j.2) ^ n, n, rfl⟩ :
          Submonoid.powers (prodSeq x (eraseSubset t j.1 j.2)))) =
      LocalizedModule.mk
        (x j.1 ^ n • (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p
          (eraseSubset t j.1 j.2))))
        (⟨prodSeq x t ^ n, n, rfl⟩ : Submonoid.powers (prodSeq x t)) :=
    locOfDvd_mk_pow_of_mul (prodSeq_erase_mul x t j.1 j.2) M _ n
  rw [hloc, units_zsmul_mk, smul_comm]

/-- Surjectivity of the colimit map `\varinjlim K^p(x^(n); M) → cechTerm x M p`. -/
private theorem koszulToCechTerm_surj (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (p : ℕ) (f : cechTerm x M p) :
    ∃ (n : ℕ) (g : (koszulCocomplex x (n + 1) M).X p), koszulToCechTerm x M (n + 1) p g = f := by
  classical
  have hrep : ∀ s : Set.powersetCard (Fin k) p,
      ∃ (m : M) (d : ℕ),
        f s = LocalizedModule.mk m (⟨prodSeq x s ^ d, d, rfl⟩ : Submonoid.powers (prodSeq x s)) :=
    fun s ↦ by
      induction f s using LocalizedModule.induction_on with
      | h m r =>
        rcases r with ⟨r, d, rfl⟩
        exact ⟨m, d, rfl⟩
  choose ms ds hds using hrep
  let N : ℕ := Finset.univ.sup ds + 1
  have hle : ∀ s, ds s ≤ N := fun s ↦
    le_trans (Finset.le_sup (Finset.mem_univ s)) (Nat.le_succ _)
  let b := (Pi.basisFun R (Fin k)).exteriorPower p
  let g : (koszulCocomplex x N M).X p :=
    ModuleCat.ofHom (b.constr R fun s ↦ prodSeq x s ^ (N - ds s) • ms s)
  refine ⟨Finset.univ.sup ds, g, ?_⟩
  ext s
  have hgs : koszulToCechTerm x M N p g s =
      LocalizedModule.mk (prodSeq x s ^ (N - ds s) • ms s)
        (⟨prodSeq x s ^ N, N, rfl⟩ : Submonoid.powers (prodSeq x s)) := by
    rw [koszulToCechTerm_apply]
    congr 1
    exact b.constr_basis R (fun s ↦ prodSeq x s ^ (N - ds s) • ms s) s
  rw [hgs, hds s]
  have hpow : (⟨prodSeq x s ^ N, N, rfl⟩ : Submonoid.powers (prodSeq x s)) =
      ⟨prodSeq x s ^ (N - ds s), N - ds s, rfl⟩ * ⟨prodSeq x s ^ ds s, ds s, rfl⟩ := by
    apply Subtype.ext
    change prodSeq x s ^ N = prodSeq x s ^ (N - ds s) * prodSeq x s ^ ds s
    rw [← pow_add, Nat.sub_add_cancel (hle s)]
  rw [hpow]
  exact LocalizedModule.mk_cancel_common_left
    (⟨prodSeq x s ^ (N - ds s), N - ds s, rfl⟩ : Submonoid.powers (prodSeq x s))
    (⟨prodSeq x s ^ ds s, ds s, rfl⟩ : Submonoid.powers (prodSeq x s)) (ms s)

/-- Injectivity (kernel vanishing in the filtered colimit) of `koszulToCechTerm`. -/
private theorem koszulToCechTerm_eq_zero_iff (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (n p : ℕ) (g : (koszulCocomplex x (n + 1) M).X p) :
    koszulToCechTerm x M (n + 1) p g = 0 ↔
      ∃ (m : ℕ) (h : n ≤ m), ((koszulCocomplexMap x M (Nat.add_le_add_right h 1)).f p) g = 0 := by
  constructor
  · intro hg
    classical
    have hkill : ∀ s : Set.powersetCard (Fin k) p,
        ∃ d : ℕ, prodSeq x s ^ d •
          (cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p s)) = 0 := by
      intro s
      have hs : koszulToCechTerm x M (n + 1) p g s = LocalizedModule.mk (0 : M) 1 := by
        simpa [cechTerm_zero_apply, LocalizedModule.zero_mk] using congrFun hg s
      rw [koszulToCechTerm_apply, LocalizedModule.mk_eq] at hs
      rcases hs with ⟨⟨r, d, rfl⟩, hd⟩
      refine ⟨d, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hd
      exact hd
    choose ds hds using hkill
    let D : ℕ := Finset.univ.sup ds
    refine ⟨n + D, Nat.le_add_right n D, ?_⟩
    apply ModuleCat.hom_ext
    apply ((Pi.basisFun R (Fin k)).exteriorPower p).ext
    intro s
    have hsub : n + D + 1 - (n + 1) = D := by omega
    have hmap : cochainHom
        (((koszulCocomplexMap x M (Nat.add_le_add_right (Nat.le_add_right n D) 1)).f p) g)
        ((Pi.basisFun R (Fin k)).exteriorPower p s) =
        prodSeq x s ^ D • cochainHom g ((Pi.basisFun R (Fin k)).exteriorPower p s) := by
      rw [koszulCocomplexMap_f_apply, exteriorPower_map_powTransition_basis, hsub,
        LinearMap.map_smul]
    have hzero : (0 : (koszulCocomplex x (n + D + 1) M).X p).hom
        ((Pi.basisFun R (Fin k)).exteriorPower p s) = 0 := rfl
    change cochainHom
        (((koszulCocomplexMap x M (Nat.add_le_add_right (Nat.le_add_right n D) 1)).f p) g)
        ((Pi.basisFun R (Fin k)).exteriorPower p s) =
      (0 : (koszulCocomplex x (n + D + 1) M).X p).hom
        ((Pi.basisFun R (Fin k)).exteriorPower p s)
    rw [hmap, hzero]
    have hle : ds s ≤ D := Finset.le_sup (Finset.mem_univ s)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hds s, smul_zero]
  · rintro ⟨m, h, hm⟩
    rw [← koszulToCechTerm_natural x M (Nat.add_le_add_right h 1) p g, hm, map_zero]

private theorem basisEraseSign_swap {I : Type*} [LinearOrder I] {s : Finset I}
    {a b : I} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ExteriorAlgebra.basisEraseSign b s * ExteriorAlgebra.basisEraseSign a (s.erase b) =
      -(ExteriorAlgebra.basisEraseSign a s * ExteriorAlgebra.basisEraseSign b (s.erase a)) := by
  rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have h1 : {j ∈ s.erase b | j < a} =
      if b < a then ({j ∈ s | j < a}).erase b else {j ∈ s | j < a} := by
    ext j
    split_ifs with hba
    · simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    · simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hj⟩, hja⟩ ↦ ⟨hj, hja⟩, fun ⟨hj, hja⟩ ↦ ?_⟩
      exact ⟨⟨fun hjb ↦ hba (hjb ▸ hja), hj⟩, hja⟩
  have h2 : {j ∈ s.erase a | j < b} =
      if a < b then ({j ∈ s | j < b}).erase a else {j ∈ s | j < b} := by
    ext j
    split_ifs with hab'
    · simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    · simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hj⟩, hjb⟩ ↦ ⟨hj, hjb⟩, fun ⟨hj, hjb⟩ ↦ ?_⟩
      exact ⟨⟨fun hja ↦ hab' (hja ▸ hjb), hj⟩, hjb⟩
  rw [h1, h2]
  apply Units.ext
  rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
  · have hnot : ¬ b < a := not_lt_of_gt hab_lt
    have ha_flt : a ∈ {j ∈ s | j < b} := Finset.mem_filter.mpr ⟨ha, hab_lt⟩
    simp only [hnot, ↓reduceIte, hab_lt, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    rw [Finset.card_erase_of_mem ha_flt]
    have hpos : 0 < ({j ∈ s | j < b}).card := Finset.card_pos.mpr ⟨a, ha_flt⟩
    set n₁ := ({j ∈ s | j < b}).card - 1
    set n₂ := ({j ∈ s | j < a}).card
    have hcard : ({j ∈ s | j < b}).card = n₁ + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hcard, pow_succ]
    ring
  · exact absurd rfl hab
  · have hnot : ¬ a < b := not_lt_of_gt hba_lt
    have hb_flt : b ∈ {j ∈ s | j < a} := Finset.mem_filter.mpr ⟨hb, hba_lt⟩
    simp only [hba_lt, ↓reduceIte, hnot, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    rw [Finset.card_erase_of_mem hb_flt]
    have hpos : 0 < ({j ∈ s | j < a}).card := Finset.card_pos.mpr ⟨b, hb_flt⟩
    set n₁ := ({j ∈ s | j < b}).card
    set n₂ := ({j ∈ s | j < a}).card - 1
    have hcard : ({j ∈ s | j < a}).card = n₂ + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hcard, pow_succ]
    ring

private theorem neg_units_zsmul {A : Type*} [AddCommGroup A] (u : ℤˣ) (x : A) :
    (-u) • x = -(u • x) := by
  rw [Units.smul_def, Units.val_neg, neg_smul, ← Units.smul_def]

/-- Consecutive Čech coboundaries compose to zero: `d^{p+1} ∘ d^p = 0`. -/
@[simp]
theorem cechDifferential_comp_cechDifferential (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    cechDifferential x M (p + 1) ∘ₗ cechDifferential x M p = 0 := by
  ext f t
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cechTerm_zero_apply,
    cechDifferential_apply, map_sum, map_zsmul_unit]
  have hpush : ∀ (s : Set.powersetCard (Fin k) (p + 2)),
      ∑ j ∈ s.1.attach, ExteriorAlgebra.basisEraseSign j.1 s.1 •
          (∑ i ∈ (eraseSubset s j.1 j.2).1.attach,
            ExteriorAlgebra.basisEraseSign i.1 (eraseSubset s j.1 j.2).1 •
              locOfDvd (prodSeq_erase_dvd x s j.1 j.2) M
                (locOfDvd (prodSeq_erase_dvd x (eraseSubset s j.1 j.2) i.1 i.2) M
                  (f (eraseSubset (eraseSubset s j.1 j.2) i.1 i.2)))) =
        ∑ a ∈ s.1.attach.sigma (fun j ↦ (eraseSubset s j.1 j.2).1.attach),
          ExteriorAlgebra.basisEraseSign a.1.1 s.1 •
            ExteriorAlgebra.basisEraseSign a.2.1 (eraseSubset s a.1.1 a.1.2).1 •
              locOfDvd (prodSeq_erase_dvd x s a.1.1 a.1.2) M
                (locOfDvd (prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2) M
                  (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2))) := by
    intro s
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Units.smul_def]
    exact map_sum (zsmulAddGroupHom (ExteriorAlgebra.basisEraseSign j.1 s.1 : ℤ)) _ _
  rw [hpush]
  have hzero : ∀ (s : Set.powersetCard (Fin k) (p + 2)),
      ∑ a ∈ s.1.attach.sigma (fun j ↦ (eraseSubset s j.1 j.2).1.attach),
        ExteriorAlgebra.basisEraseSign a.1.1 s.1 •
          ExteriorAlgebra.basisEraseSign a.2.1 (eraseSubset s a.1.1 a.1.2).1 •
            locOfDvd (prodSeq_erase_dvd x s a.1.1 a.1.2) M
              (locOfDvd (prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2) M
                (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2))) = 0 := by
    intro s
    have hlin : ∀ (a : Σ j : {j // j ∈ s.1}, {i // i ∈ (eraseSubset s j.1 j.2).1}),
        locOfDvd (prodSeq_erase_dvd x s a.1.1 a.1.2) M
          (locOfDvd (prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2) M
            (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2))) =
        locOfDvd ((prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2).trans
          (prodSeq_erase_dvd x s a.1.1 a.1.2)) M
          (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2)) := fun a ↦ by
      rw [← LinearMap.comp_apply, locOfDvd_comp]
    have hsum_eq :
        ∑ a ∈ s.1.attach.sigma (fun j ↦ (eraseSubset s j.1 j.2).1.attach),
          ExteriorAlgebra.basisEraseSign a.1.1 s.1 •
            ExteriorAlgebra.basisEraseSign a.2.1 (eraseSubset s a.1.1 a.1.2).1 •
              locOfDvd (prodSeq_erase_dvd x s a.1.1 a.1.2) M
                (locOfDvd (prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2) M
                  (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2))) =
        ∑ a ∈ s.1.attach.sigma (fun j ↦ (eraseSubset s j.1 j.2).1.attach),
          ExteriorAlgebra.basisEraseSign a.1.1 s.1 •
            ExteriorAlgebra.basisEraseSign a.2.1 (eraseSubset s a.1.1 a.1.2).1 •
              locOfDvd ((prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2).trans
                (prodSeq_erase_dvd x s a.1.1 a.1.2)) M
                (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 a.2.2)) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hlin a]
    rw [hsum_eq]
    let inv : (a : Σ j : {j // j ∈ s.1}, {i // i ∈ (eraseSubset s j.1 j.2).1}) →
        Σ j : {j // j ∈ s.1}, {i // i ∈ (eraseSubset s j.1 j.2).1} := fun a ↦
      have ha2s : a.2.1 ∈ s.1 := Finset.mem_of_mem_erase a.2.2
      have hne : a.1.1 ≠ a.2.1 := (Finset.ne_of_mem_erase a.2.2).symm
      ⟨⟨a.2.1, ha2s⟩, ⟨a.1.1, Finset.mem_erase.mpr ⟨hne, a.1.2⟩⟩⟩
    refine Finset.sum_involution (fun a _ ↦ inv a) (fun a _ ↦ ?_) (fun a _ ↦ ?_)
      (fun a _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
      (fun a _ ↦ ?_)
    · have ha2mem : a.2.1 ∈ s.1.erase a.1.1 := a.2.2
      have ha2s : a.2.1 ∈ s.1 := Finset.mem_of_mem_erase ha2mem
      have hne : a.2.1 ≠ a.1.1 := Finset.ne_of_mem_erase ha2mem
      have hsub : eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 ha2mem =
          eraseSubset (eraseSubset s a.2.1 ha2s) a.1.1
            (Finset.mem_erase.mpr ⟨hne.symm, a.1.2⟩) := by
        apply Subtype.ext
        simp only [eraseSubset, Set.powersetCard.val_ofCard, Finset.erase_right_comm]
      have hsign : ExteriorAlgebra.basisEraseSign a.2.1 s.1 *
          ExteriorAlgebra.basisEraseSign a.1.1 (eraseSubset s a.2.1 ha2s).1 =
          -(ExteriorAlgebra.basisEraseSign a.1.1 s.1 *
            ExteriorAlgebra.basisEraseSign a.2.1 (eraseSubset s a.1.1 a.1.2).1) := by
        simp only [eraseSubset, Set.powersetCard.val_ofCard]
        exact basisEraseSign_swap a.1.2 ha2s hne.symm
      dsimp only [inv]
      rw [← mul_smul, ← mul_smul, hsign, neg_units_zsmul]
      have hterm :
          locOfDvd ((prodSeq_erase_dvd x (eraseSubset s a.2.1 ha2s) a.1.1
              (Finset.mem_erase.mpr ⟨hne.symm, a.1.2⟩)).trans
            (prodSeq_erase_dvd x s a.2.1 ha2s)) M
            (f (eraseSubset (eraseSubset s a.2.1 ha2s) a.1.1
              (Finset.mem_erase.mpr ⟨hne.symm, a.1.2⟩))) =
          locOfDvd ((prodSeq_erase_dvd x (eraseSubset s a.1.1 a.1.2) a.2.1 ha2mem).trans
            (prodSeq_erase_dvd x s a.1.1 a.1.2)) M
            (f (eraseSubset (eraseSubset s a.1.1 a.1.2) a.2.1 ha2mem)) := by
        have hgen :
            ∀ {u v : Set.powersetCard (Fin k) p} (huv : u = v)
              (du : prodSeq x u ∣ prodSeq x s) (dv : prodSeq x v ∣ prodSeq x s),
              locOfDvd du M (f u) = locOfDvd dv M (f v) := by
          rintro u v rfl du dv
          rfl
        exact hgen hsub.symm _ _
      rw [hterm, add_neg_cancel]
    · intro _ hinv
      have h1 : a.2.1 = a.1.1 := congrArg (fun z ↦ z.1.1) hinv
      exact Finset.ne_of_mem_erase a.2.2 h1
    · rcases a with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      rfl
  exact hzero t

/-- The **algebraic Čech complex** `\check{C}_x(M)` of `M` with respect to `x : Fin k → R`,
as an `ℕ`-indexed cochain complex in `ModuleCat.{max u v} R`. -/
@[expose] def cechComplex (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (cechTerm x M p))
    (fun p ↦ ModuleCat.ofHom (cechDifferential x M p))
    fun p ↦ ModuleCat.hom_ext (cechDifferential_comp_cechDifferential x M p)

@[simp]
theorem cechComplex_X (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    (cechComplex x M).X p = ModuleCat.of R (cechTerm x M p) := by
  rfl

theorem cechComplex_d (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    (cechComplex x M).d p (p + 1) = ModuleCat.ofHom (cechDifferential x M p) := by
  simp [cechComplex]

@[simp]
theorem cechComplex_d_apply (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (p : ℕ) (f : cechTerm x M p) :
    ((cechComplex x M).d p (p + 1)).hom f = cechDifferential x M p f :=
  congr($(cechComplex_d x M p).hom f)

/-- The `i`-th Čech cohomology module `\check{H}^i_x(M) = H^i(\check{C}_x(M))`. -/
@[expose] def cechCohomology (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) :
    ModuleCat.{max u v} R :=
  (cechComplex x M).homology i

/-- Definitional expansion of `cechCohomology`. -/
theorem cechCohomology_def (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) :
    cechCohomology x M i = (cechComplex x M).homology i := by
  rfl

/-- The cochain map `K^•(x^(n); M) ⟶ \check{C}_x(M)`. -/
@[expose] def koszulCocomplexToCech (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    koszulCocomplex x n M ⟶ cechComplex x M :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (koszulToCechTerm x M n p)) fun p ↦ by
    rw [cechComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun g ↦ koszulToCechTerm_comm x M n p g)

@[simp]
theorem koszulCocomplexToCech_f (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n p : ℕ) :
    (koszulCocomplexToCech x M n).f p = ModuleCat.ofHom (koszulToCechTerm x M n p) := by
  rfl

/-- The cocone on `koszulCocomplexDiagram x M` with point `cechComplex x M`. -/
@[expose] def cechCocone (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    Cocone (koszulCocomplexDiagram x M) where
  pt := cechComplex x M
  ι :=
    { app := fun n ↦ koszulCocomplexToCech x M (n + 1)
      naturality := fun n m f ↦ by
        ext p g
        change koszulToCechTerm x M (m + 1) p
          (((koszulCocomplexMap x M (Nat.add_le_add_right (leOfHom f) 1)).f p) g) =
          koszulToCechTerm x M (n + 1) p g
        exact koszulToCechTerm_natural x M (Nat.add_le_add_right (leOfHom f) 1) p g }

@[simp]
theorem cechCocone_pt (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    (cechCocone x M).pt = cechComplex x M := by
  rfl

@[simp]
theorem cechCocone_ι_app (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    (cechCocone x M).ι.app n = koszulCocomplexToCech x M (n + 1) := by
  rfl

/-- Degreewise, `cechTerm x M p` is the colimit of `K^p(x^(n + 1); M)` in `ModuleCat R`. -/
private def isColimitCechCoconeEval (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (p : ℕ) :
    IsColimit ((HomologicalComplex.eval _ (ComplexShape.up ℕ) p).mapCocone (cechCocone x M)) := by
  let evalF := koszulCocomplexDiagram x M ⋙ HomologicalComplex.eval (ModuleCat.{u} R)
    (ComplexShape.up ℕ) p
  have hwd : ∀ (s : Cocone evalF) {n₁ n₂ : ℕ} {g₁ : (koszulCocomplex x (n₁ + 1) M).X p}
      {g₂ : (koszulCocomplex x (n₂ + 1) M).X p},
      koszulToCechTerm x M (n₁ + 1) p g₁ = koszulToCechTerm x M (n₂ + 1) p g₂ →
      (s.ι.app n₁).hom g₁ = (s.ι.app n₂).hom g₂ := by
    intro s n₁ n₂ g₁ g₂ h
    let N := max n₁ n₂
    let h₁ : n₁ ≤ N := le_max_left n₁ n₂
    let h₂ : n₂ ≤ N := le_max_right n₁ n₂
    let g₁' := ((koszulCocomplexMap x M (Nat.add_le_add_right h₁ 1)).f p) g₁
    let g₂' := ((koszulCocomplexMap x M (Nat.add_le_add_right h₂ 1)).f p) g₂
    have hdiff : koszulToCechTerm x M (N + 1) p (g₁' - g₂') = 0 := by
      rw [map_sub, koszulToCechTerm_natural, koszulToCechTerm_natural, h, sub_self]
    obtain ⟨m, hNm, hm0⟩ := (koszulToCechTerm_eq_zero_iff x M N p (g₁' - g₂')).mp hdiff
    have heq : ((koszulCocomplexMap x M (Nat.add_le_add_right (h₁.trans hNm) 1)).f p) g₁ =
        ((koszulCocomplexMap x M (Nat.add_le_add_right (h₂.trans hNm) 1)).f p) g₂ := by
      have h1' : ((koszulCocomplexMap x M (Nat.add_le_add_right hNm 1)).f p) g₁' =
          ((koszulCocomplexMap x M (Nat.add_le_add_right (h₁.trans hNm) 1)).f p) g₁ := by
        have hc := congrArg (fun φ : koszulCocomplex x (n₁ + 1) M ⟶ koszulCocomplex x (m + 1) M ↦
          (φ.f p).hom g₁)
          (koszulCocomplexMap_comp x M (Nat.add_le_add_right h₁ 1) (Nat.add_le_add_right hNm 1))
        exact hc
      have h2' : ((koszulCocomplexMap x M (Nat.add_le_add_right hNm 1)).f p) g₂' =
          ((koszulCocomplexMap x M (Nat.add_le_add_right (h₂.trans hNm) 1)).f p) g₂ := by
        have hc := congrArg (fun φ : koszulCocomplex x (n₂ + 1) M ⟶ koszulCocomplex x (m + 1) M ↦
          (φ.f p).hom g₂)
          (koszulCocomplexMap_comp x M (Nat.add_le_add_right h₂ 1) (Nat.add_le_add_right hNm 1))
        exact hc
      rw [map_sub] at hm0
      rw [← h1', ← h2']
      exact sub_eq_zero.mp hm0
    have hw₁ : (s.ι.app m).hom
        (((koszulCocomplexMap x M (Nat.add_le_add_right (h₁.trans hNm) 1)).f p) g₁) =
        (s.ι.app n₁).hom g₁ :=
      congrArg (fun φ : evalF.obj n₁ ⟶ s.pt ↦ φ.hom g₁) (s.w (homOfLE (h₁.trans hNm)))
    have hw₂ : (s.ι.app m).hom
        (((koszulCocomplexMap x M (Nat.add_le_add_right (h₂.trans hNm) 1)).f p) g₂) =
        (s.ι.app n₂).hom g₂ :=
      congrArg (fun φ : evalF.obj n₂ ⟶ s.pt ↦ φ.hom g₂) (s.w (homOfLE (h₂.trans hNm)))
    rw [← hw₁, ← hw₂]
    exact congrArg (s.ι.app m).hom heq
  let descMap (s : Cocone evalF) :
      ((HomologicalComplex.eval _ (ComplexShape.up ℕ) p).mapCocone (cechCocone x M)).pt ⟶ s.pt :=
    ModuleCat.ofHom (X := cechTerm x M p) (Y := s.pt)
      { toFun := fun f ↦
          (s.ι.app (koszulToCechTerm_surj x M p f).choose).hom
            (koszulToCechTerm_surj x M p f).choose_spec.choose
        map_add' := fun f₁ f₂ ↦ by
          let n₁ := (koszulToCechTerm_surj x M p f₁).choose
          let g₁ := (koszulToCechTerm_surj x M p f₁).choose_spec.choose
          have hg₁ : koszulToCechTerm x M (n₁ + 1) p g₁ = f₁ :=
            (koszulToCechTerm_surj x M p f₁).choose_spec.choose_spec
          let n₂ := (koszulToCechTerm_surj x M p f₂).choose
          let g₂ := (koszulToCechTerm_surj x M p f₂).choose_spec.choose
          have hg₂ : koszulToCechTerm x M (n₂ + 1) p g₂ = f₂ :=
            (koszulToCechTerm_surj x M p f₂).choose_spec.choose_spec
          let N := max n₁ n₂
          let h₁ : n₁ ≤ N := le_max_left n₁ n₂
          let h₂ : n₂ ≤ N := le_max_right n₁ n₂
          let g₁' := ((koszulCocomplexMap x M (Nat.add_le_add_right h₁ 1)).f p) g₁
          let g₂' := ((koszulCocomplexMap x M (Nat.add_le_add_right h₂ 1)).f p) g₂
          have hsum : koszulToCechTerm x M (N + 1) p (g₁' + g₂') = f₁ + f₂ := by
            rw [map_add, koszulToCechTerm_natural, koszulToCechTerm_natural, hg₁, hg₂]
          have hadd' :
              (s.ι.app (koszulToCechTerm_surj x M p (f₁ + f₂)).choose).hom
                (koszulToCechTerm_surj x M p (f₁ + f₂)).choose_spec.choose =
              (s.ι.app N).hom (g₁' + g₂') :=
            hwd s ((koszulToCechTerm_surj x M p (f₁ + f₂)).choose_spec.choose_spec.trans hsum.symm)
          have hmap_add : (s.ι.app N).hom (g₁' + g₂') =
              (s.ι.app N).hom g₁' + (s.ι.app N).hom g₂' :=
            (s.ι.app N).hom.map_add g₁' g₂'
          have hw₁ : (s.ι.app N).hom g₁' = (s.ι.app n₁).hom g₁ :=
            congrArg (fun φ : evalF.obj n₁ ⟶ s.pt ↦ φ.hom g₁) (s.w (homOfLE h₁))
          have hw₂ : (s.ι.app N).hom g₂' = (s.ι.app n₂).hom g₂ :=
            congrArg (fun φ : evalF.obj n₂ ⟶ s.pt ↦ φ.hom g₂) (s.w (homOfLE h₂))
          exact hadd'.trans (hmap_add.trans (congrArg₂ (· + ·) hw₁ hw₂))
        map_smul' := fun r f ↦ by
          let n := (koszulToCechTerm_surj x M p f).choose
          let g := (koszulToCechTerm_surj x M p f).choose_spec.choose
          have hg : koszulToCechTerm x M (n + 1) p g = f :=
            (koszulToCechTerm_surj x M p f).choose_spec.choose_spec
          have hsm : koszulToCechTerm x M (n + 1) p (r • g) = r • f := by
            rw [map_smul, hg]
          have hsm' :
              (s.ι.app (koszulToCechTerm_surj x M p (r • f)).choose).hom
                (koszulToCechTerm_surj x M p (r • f)).choose_spec.choose =
              (s.ι.app n).hom (r • g) :=
            hwd s ((koszulToCechTerm_surj x M p (r • f)).choose_spec.choose_spec.trans hsm.symm)
          have hmap_smul : (s.ι.app n).hom (r • g) = r • (s.ι.app n).hom g :=
            (s.ι.app n).hom.map_smul r g
          exact hsm'.trans hmap_smul }
  refine IsColimit.mk descMap (fun s n ↦ ?_) (fun s m hm ↦ ?_)
  · apply ModuleCat.hom_ext
    ext g
    change (s.ι.app (koszulToCechTerm_surj x M p (koszulToCechTerm x M (n + 1) p g)).choose).hom
      (koszulToCechTerm_surj x M p (koszulToCechTerm x M (n + 1) p g)).choose_spec.choose =
      (s.ι.app n).hom g
    exact hwd s (koszulToCechTerm_surj x M p
      (koszulToCechTerm x M (n + 1) p g)).choose_spec.choose_spec
  · apply ModuleCat.hom_ext
    ext f
    obtain ⟨n, g, rfl⟩ := koszulToCechTerm_surj x M p f
    have hmn : m.hom (koszulToCechTerm x M (n + 1) p g) = (s.ι.app n).hom g :=
      congrArg (fun φ : evalF.obj n ⟶ s.pt ↦ φ.hom g) (hm n)
    rw [hmn]
    change (s.ι.app n).hom g =
      (s.ι.app (koszulToCechTerm_surj x M p (koszulToCechTerm x M (n + 1) p g)).choose).hom
        (koszulToCechTerm_surj x M p (koszulToCechTerm x M (n + 1) p g)).choose_spec.choose
    exact (hwd s (koszulToCechTerm_surj x M p
      (koszulToCechTerm x M (n + 1) p g)).choose_spec.choose_spec).symm

/-- **Colimit identification of the algebraic Čech complex**: `\varinjlim_{n ≥ 1} K^•(x^(n); M) ≅
\check{C}_x(M)` as a colimit cocone in `CochainComplex (ModuleCat R) ℕ`. -/
def isColimitCechCocone (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    IsColimit (cechCocone x M) :=
  HomologicalComplex.isColimitOfEval _ _ (isColimitCechCoconeEval x M)

/-- **Colimit identification on cohomology**: `\varinjlim_{n ≥ 1} H^i(x^(n); M) ≅ \check{H}^i_x(M)`
as a colimit cocone in `ModuleCat R`. -/
def isColimitCechCohomologyCocone (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (i : ℕ) :
    IsColimit
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) i).mapCocone
        (cechCocone x M)) := by
  have : AB5OfSize.{0, 0} (ModuleCat.{u} R) := TauCeti.moduleCat_ab5OfSize.{0, 0, u} R
  have : HasExactColimitsOfShape ℕ (ModuleCat.{u} R) := AB5OfSize.ofShape ℕ
  exact isColimitOfPreserves
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) i)
    (isColimitCechCocone x M)

private def koszulCohomologyDirectLimitFwd (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) :
    koszulCohomologyDirectLimit x M i →ₗ[R] cechCohomology x M i :=
  koszulCohomologyDirectLimitLift x M i
    (fun n ↦ (HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom)
    fun n _m h z ↦
      congrArg (fun φ : koszulCohomology x (n + 1) M i ⟶ cechCohomology x M i ↦ φ.hom z)
        (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) i).mapCocone
          (cechCocone x M)).w (homOfLE h))

private def koszulCohomologyDirectLimitCocone (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) :
    Cocone (koszulCohomologyDiagram x M i) where
  pt := ModuleCat.of R (koszulCohomologyDirectLimit x M i)
  ι :=
    { app := fun n ↦ ModuleCat.ofHom (koszulCohomologyDirectLimitOf x M i n)
      naturality := fun n m f ↦ by
        apply ModuleCat.hom_ext
        ext z
        change koszulCohomologyDirectLimitOf x M i m
          ((HomologicalComplex.homologyMap
            (koszulCocomplexMap x M (Nat.add_le_add_right (leOfHom f) 1)) i).hom z) =
          koszulCohomologyDirectLimitOf x M i n z
        exact koszulCohomologyDirectLimitOf_transition x M i (leOfHom f) z }

private def koszulCohomologyDirectLimitBwd (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) :
    cechCohomology x M i →ₗ[R] koszulCohomologyDirectLimit x M i :=
  ((isColimitCechCohomologyCocone x M i).desc (koszulCohomologyDirectLimitCocone x M i)).hom

/-- The canonical `R`-linear equivalence
`\varinjlim_{n ≥ 1} H^i(x^(n); M) ≃ₗ[R] \check{H}^i_x(M)`. -/
def koszulCohomologyDirectLimitEquivCech (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) :
    koszulCohomologyDirectLimit x M i ≃ₗ[R] cechCohomology x M i := by
  refine LinearEquiv.ofLinearMap (koszulCohomologyDirectLimitFwd x M i)
    (koszulCohomologyDirectLimitBwd x M i) ?_ ?_
  · have hcomp :
        (ModuleCat.ofHom
          (koszulCohomologyDirectLimitFwd x M i ∘ₗ koszulCohomologyDirectLimitBwd x M i) :
            cechCohomology x M i ⟶ cechCohomology x M i) =
          𝟙 (cechCohomology x M i) := by
      refine (isColimitCechCohomologyCocone x M i).hom_ext fun n ↦ ?_
      have hfac := (isColimitCechCohomologyCocone x M i).fac
        (koszulCohomologyDirectLimitCocone x M i) n
      apply ModuleCat.hom_ext
      ext z
      have hfac' : koszulCohomologyDirectLimitBwd x M i
          ((HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom z) =
          koszulCohomologyDirectLimitOf x M i n z :=
        congrArg
          (fun φ : koszulCohomology x (n + 1) M i ⟶
              ModuleCat.of R (koszulCohomologyDirectLimit x M i) ↦
            φ.hom z) hfac
      change koszulCohomologyDirectLimitFwd x M i
          (koszulCohomologyDirectLimitBwd x M i
            ((HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom z)) =
        (HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom z
      rw [hfac']
      exact koszulCohomologyDirectLimitLift_of x M i _ _ n z
    exact congrArg ModuleCat.Hom.hom hcomp
  · refine koszulCohomologyDirectLimit_hom_ext x M i fun n ↦ ?_
    ext z
    have hfac := (isColimitCechCohomologyCocone x M i).fac
      (koszulCohomologyDirectLimitCocone x M i) n
    have hfac' : koszulCohomologyDirectLimitBwd x M i
        ((HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom z) =
        koszulCohomologyDirectLimitOf x M i n z :=
      congrArg
        (fun φ : koszulCohomology x (n + 1) M i ⟶
            ModuleCat.of R (koszulCohomologyDirectLimit x M i) ↦
          φ.hom z) hfac
    change koszulCohomologyDirectLimitBwd x M i
        (koszulCohomologyDirectLimitFwd x M i (koszulCohomologyDirectLimitOf x M i n z)) =
      koszulCohomologyDirectLimitOf x M i n z
    have hfwd : koszulCohomologyDirectLimitFwd x M i
        (koszulCohomologyDirectLimitOf x M i n z) =
        (HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom z :=
      koszulCohomologyDirectLimitLift_of x M i _ _ n z
    rw [hfwd, hfac']

@[simp]
theorem koszulCohomologyDirectLimitEquivCech_of (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i n : ℕ) (z : koszulCohomology x (n + 1) M i) :
    koszulCohomologyDirectLimitEquivCech x M i (koszulCohomologyDirectLimitOf x M i n z) =
      (HomologicalComplex.homologyMap (koszulCocomplexToCech x M (n + 1)) i).hom z :=
  koszulCohomologyDirectLimitLift_of x M i _ _ n z

end CechComplex

end Papers.arxiv_2406_18185
