module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finsupp.Pointwise
public import Papers.arxiv_2405_16342.Defs

import PaperLib.RingTheory.Jacobson.NormalizingBasis
import Mathlib.RingTheory.Jacobson.Polynomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 1): Dorroh Extension, Example 1, Lemma 3, and Ore Ideal Extensions

This module formalizes the opening structural results of Section 2 of Jooyoung Shin,
*"Jacobson radicals of Ore extensions"* (`arXiv:2405.16342v3`):

1. **Dorroh Extension (`main.tex:82-84`)**:
   - `dorrohAut`, `dorrohDeriv`, `dorrohQuotHom`, `dorroh_jacobson_coeff_fst_eq_zero`: extending
     $(\sigma, D)$ from a non-unital $F$-algebra $R$ to its Dorroh unitization $R^\# = R \oplus F$
     and showing $R^\#[x;\sigma^\#,D^\#]/R[x;\sigma,D] \cong F[x]$, so every polynomial in
     $J(R^\#[x;\sigma^\#,D^\#])$ has all coefficients in $R$.
2. **Radical Contraction**:
   - `jacobsonInterIdeal_le_jacobson`: $J(R[x;\sigma,D]) \cap R \subseteq J(R)$ via the left
     $R$-linear constant-term retraction (`Subring.jacobson_comap_le_of_hasLeftRetraction`).
3. **Example 1 (`\label{ex1}`, Bedi–Ram Example 3.5, `main.tex:166-172`)**:
   - On the Dorroh extension $R^\#$ of $\bigoplus_{i \in \mathbb{Z}} S_i$ with bilateral
     right-shift $\sigma^\#$ and $D = 0$, every $(n - m + 2)$-fold product from
     $(a x) R^\#[x;\sigma^\#,0]$ vanishes when $\mathrm{supp}(a) \subseteq [m, n]$
     (`example1_prod_eq_zero_of_support_subset`), so $R \subseteq K$, while
     $J(R^\#[x;\sigma^\#,0]) \neq (J(R^\#[x;\sigma^\#,0]) \cap R^\#)[x;\sigma^\#,0]$ whenever
     $J(S) \neq S$ (witnessed explicitly for $S = F$).
4. **Lemma 3 (`\label{l3}`, `main.tex:185-231`) and Ore Ideal Extensions (`main.tex:160,181`)**:
   - `leadingCoeffJacobsonIdeal`, `lemma3_leadingCoeffJacobsonIdeal_isTwoSided`,
     `lemma3_leadingCoeffJacobsonIdeal_mapsTo_sigma`,
     `lemma3_leadingCoeffJacobsonIdeal_mapsTo_sigma_symm`,
     `lemma3_leadingCoeffJacobsonIdeal_mapsTo_deriv`, `lemma3_leadingCoeff_isSigmaDerivIdeal`,
     and `lemma3_leadingCoeff_isSigmaDerivIdeal_ring`: when $\sigma$ is an automorphism and
     $D \sigma = \sigma D$, the set $A = \{\mathrm{lc}(f) \mid f \in J(R[x;\sigma,D])\}$ of
     leading coefficients is a two-sided $(\sigma, D)$-ideal of $R$.
   - `oreIdealExtension` and `oreIdealExtension_isTwoSided`: for any two-sided $(\sigma, D)$-ideal
     $I$ of $R$, $I[x;\sigma,D]$ is a two-sided ideal of $R[x;\sigma,D]$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension
open scoped BigOperators

/-! ### 1. Dorroh Extension (`main.tex:82-84`) -/

section Dorroh

variable {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
  [SMulCommClass F R R] [IsScalarTower F R R]

/-- The $F$-algebra automorphism $\sigma^\#$ on the Dorroh unitization `Unitization F R`
extending a non-unital $F$-algebra automorphism $\sigma$ of $R$ via `(m, r) ↦ (m, σ r)`
(`main.tex:82-84`). -/
def dorrohAut (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r) :
    Unitization F R ≃ₐ[F] Unitization F R where
  toFun x := Unitization.mk (x.fst, σ x.snd)
  invFun x := Unitization.mk (x.fst, σ.symm x.snd)
  left_inv x := by
    apply Unitization.ext
    · rfl
    · exact σ.symm_apply_apply x.snd
  right_inv x := by
    apply Unitization.ext
    · rfl
    · exact σ.apply_symm_apply x.snd
  map_mul' x y := by
    apply Unitization.ext
    · rfl
    · change σ (x.fst • y.snd + y.fst • x.snd + x.snd * y.snd) =
        x.fst • σ y.snd + y.fst • σ x.snd + σ x.snd * σ y.snd
      rw [map_add, map_add, hσ, hσ, map_mul]
  map_add' x y := by
    apply Unitization.ext
    · rfl
    · exact map_add σ x.snd y.snd
  commutes' c := by
    apply Unitization.ext
    · rfl
    · exact map_zero σ

@[simp]
theorem dorrohAut_fst (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (x : Unitization F R) : (dorrohAut σ hσ x).fst = x.fst := by
  rfl

@[simp]
theorem dorrohAut_snd (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (x : Unitization F R) : (dorrohAut σ hσ x).snd = σ x.snd := by
  rfl

@[simp]
theorem dorrohAut_inl (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r) (m : F) :
    dorrohAut σ hσ (Unitization.inl m) = Unitization.inl m := by
  apply Unitization.ext <;> simp

@[simp]
theorem dorrohAut_inr (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r) (r : R) :
    dorrohAut σ hσ (Unitization.inr r) = Unitization.inr (σ r) := by
  apply Unitization.ext <;> simp

@[simp]
theorem dorrohAut_symm_fst (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (x : Unitization F R) : ((dorrohAut σ hσ).symm x).fst = x.fst := by
  rfl

@[simp]
theorem dorrohAut_symm_snd (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (x : Unitization F R) : ((dorrohAut σ hσ).symm x).snd = σ.symm x.snd := by
  rfl

@[simp]
theorem dorrohAut_symm_inr (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r) (r : R) :
    (dorrohAut σ hσ).symm (Unitization.inr r) = Unitization.inr (σ.symm r) := by
  apply Unitization.ext <;> simp

/-- The $\sigma^\#$-derivation $D^\#$ on `Unitization F R` extending an $F$-linear
$\sigma$-derivation $D$ on $R$ via `(m, r) ↦ (0, D r)` (`main.tex:84`). -/
def dorrohDeriv (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b) :
    SigmaDerivation (dorrohAut σ hσ).toAlgHom where
  toFun x := Unitization.inr (D x.snd)
  map_add' x y := by
    apply Unitization.ext
    · simp
    · exact map_add D x.snd y.snd
  map_smul' c x := by
    apply Unitization.ext
    · simp
    · exact map_smul D c x.snd
  leibniz' x y := by
    apply Unitization.ext
    · simp
    · change D (x.fst • y.snd + y.fst • x.snd + x.snd * y.snd) =
        (x.fst • D y.snd + (0 : F) • σ x.snd + σ x.snd * D y.snd) +
          ((0 : F) • y.snd + y.fst • D x.snd + D x.snd * y.snd)
      rw [map_add, map_add, map_smul, map_smul, hD]
      simp only [zero_smul, add_zero, zero_add]
      abel
  map_one' := by
    apply Unitization.ext
    · simp
    · exact map_zero D

@[simp]
theorem dorrohDeriv_fst (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b)
    (x : Unitization F R) : (dorrohDeriv σ hσ D hD x).fst = 0 := by
  rfl

@[simp]
theorem dorrohDeriv_snd (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b)
    (x : Unitization F R) : (dorrohDeriv σ hσ D hD x).snd = D x.snd := by
  rfl

/-- The canonical surjective $F$-algebra homomorphism
$R^\#[x;\sigma^\#,D^\#] \to F[x]$ sending $C(m, r) \mapsto C(m)$ and $X \mapsto X$
(`main.tex:84`). -/
noncomputable def dorrohQuotHom (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b) :
    OreExtension (dorrohAut σ hσ).toAlgHom (dorrohDeriv σ hσ D hD) →ₐ[F] Polynomial F :=
  liftAlgHom
    ((Algebra.ofId F (Polynomial F)).comp (Unitization.fstHom F R))
    Polynomial.X
    (fun a ↦ by
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, Polynomial.algebraMap_eq,
        Unitization.fstHom_apply, AlgEquiv.coe_toAlgHom, dorrohAut_fst, dorrohDeriv_fst,
        map_zero, add_zero]
      exact Polynomial.X_mul_C a.fst)

@[simp]
theorem dorrohQuotHom_C (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b) (x : Unitization F R) :
    dorrohQuotHom σ hσ D hD (C x) = Polynomial.C x.fst := by
  simp [dorrohQuotHom]

@[simp]
theorem dorrohQuotHom_X (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b) :
    dorrohQuotHom σ hσ D hD X = Polynomial.X := by
  simp [dorrohQuotHom]

@[simp]
theorem coeff_dorrohQuotHom (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b)
    (p : OreExtension (dorrohAut σ hσ).toAlgHom (dorrohDeriv σ hσ D hD)) (k : ℕ) :
    (dorrohQuotHom σ hσ D hD p).coeff k = (coeff p k).fst := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add d a q _ _ ih =>
    have hmon : dorrohQuotHom σ hσ D hD (monomial d a) = Polynomial.monomial d a.fst := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, dorrohQuotHom_C, dorrohQuotHom_X,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_add, Polynomial.coeff_add, coeff_add, Unitization.fst_add, ih, hmon,
      Polynomial.coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Unitization.fst_zero]

/-- `dorrohQuotHom` is surjective onto `Polynomial F`. -/
theorem dorrohQuotHom_surjective (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b) :
    Function.Surjective (dorrohQuotHom σ hσ D hD) := by
  intro q
  refine ⟨∑ k ∈ q.support, monomial k (Unitization.inl (q.coeff k)), ?_⟩
  ext n
  rw [coeff_dorrohQuotHom, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hn : n ∈ q.support
  · rw [Finset.sum_ite_eq' q.support n, ite_eq_left_iff.mpr (fun h ↦ (h hn).elim),
      Unitization.fst_inl]
  · rw [Finset.sum_ite_eq' q.support n, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
      Unitization.fst_zero, Polynomial.notMem_support_iff.mp hn]

/-- The kernel of `dorrohQuotHom` consists precisely of Ore polynomials whose coefficients all
lie in `R` (i.e., have vanishing scalar component `.fst = 0`). -/
theorem mem_ker_dorrohQuotHom_iff (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b)
    (p : OreExtension (dorrohAut σ hσ).toAlgHom (dorrohDeriv σ hσ D hD)) :
    p ∈ RingHom.ker (dorrohQuotHom σ hσ D hD).toRingHom ↔ ∀ k : ℕ, (coeff p k).fst = 0 := by
  rw [RingHom.mem_ker]
  change dorrohQuotHom σ hσ D hD p = 0 ↔ ∀ k : ℕ, (coeff p k).fst = 0
  constructor
  · intro h k
    have hk := congrArg (fun q : Polynomial F ↦ q.coeff k) h
    simpa only [coeff_dorrohQuotHom, Polynomial.coeff_zero] using hk
  · intro hk
    ext k
    simpa only [coeff_dorrohQuotHom, Polynomial.coeff_zero] using hk k

end Dorroh

/-- A surjective ring homomorphism maps the Jacobson radical into the Jacobson radical. -/
private theorem map_mem_jacobson_of_surjective {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) {a : A} (ha : a ∈ Ring.jacobson A) :
    f a ∈ Ring.jacobson B := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at ha ⊢
  intro b
  obtain ⟨x, rfl⟩ := hf b
  have hu : IsUnit (f (1 + x * a)) := (ha x).map f
  simpa only [map_add, map_one, map_mul] using hu

/-- For any field `F`, the polynomial ring `Polynomial F` has trivial Jacobson radical. -/
theorem ring_jacobson_polynomial_eq_bot (F : Type*) [Field F] :
    Ring.jacobson (Polynomial F) = ⊥ := by
  apply Ring.jacobson_polynomial_eq_bot_of_jacobson_eq_bot
  rw [Ring.jacobson_eq_sInf_isMaximal, eq_bot_iff]
  exact sInf_le Ideal.bot_isMaximal

/-- **Dorroh reduction (`main.tex:82-84`)**: over any field `F`, every polynomial in the Jacobson
radical of the unitized Ore extension $R^\#[x;\sigma^\#,D^\#]$ has all coefficients in $R$
(i.e. vanishing scalar component `.fst = 0`). -/
theorem dorroh_jacobson_coeff_fst_eq_zero {F R : Type*} [Field F] [NonUnitalRing R] [Module F R]
    [SMulCommClass F R R] [IsScalarTower F R R]
    (σ : R ≃+* R) (hσ : ∀ (c : F) (r : R), σ (c • r) = c • σ r)
    (D : R →ₗ[F] R) (hD : ∀ a b : R, D (a * b) = σ a * D b + D a * b)
    {p : OreExtension (dorrohAut σ hσ).toAlgHom (dorrohDeriv σ hσ D hD)}
    (hp : p ∈ Ring.jacobson (OreExtension (dorrohAut σ hσ).toAlgHom (dorrohDeriv σ hσ D hD)))
    (k : ℕ) : (coeff p k).fst = 0 := by
  have hmem : dorrohQuotHom σ hσ D hD p ∈ Ring.jacobson (Polynomial F) :=
    map_mem_jacobson_of_surjective (dorrohQuotHom σ hσ D hD).toRingHom
      (dorrohQuotHom_surjective σ hσ D hD) hp
  rw [ring_jacobson_polynomial_eq_bot, Submodule.mem_bot] at hmem
  have hk := congrArg (fun q : Polynomial F ↦ q.coeff k) hmem
  simpa only [coeff_dorrohQuotHom, Polynomial.coeff_zero] using hk

/-! ### 2. Radical Contraction -/

/-- For any Ore extension $R[x;\sigma,D]$, constant-term extraction `coeff · 0` is a left
$R$-linear retraction, so $J(R[x;\sigma,D]) \cap R \subseteq J(R)$ by
`Subring.jacobson_comap_le_of_hasLeftRetraction`. -/
theorem jacobsonInterIdeal_le_jacobson {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) :
    jacobsonInterIdeal σ D ≤ Ring.jacobson R := by
  let R' : Subring (OreExtension σ D) := (CRingHom (σ := σ) (δ := D)).range
  let e : R ≃+* R' := RingEquiv.ofBijective
    ((CRingHom (σ := σ) (δ := D)).codRestrict R' fun r ↦ ⟨r, rfl⟩)
    ⟨fun a b h ↦ CRingHom_injective (congrArg Subtype.val h),
      fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
  have hret : R'.HasLeftRetraction := by
    rw [R'.hasLeftRetraction_def]
    refine ⟨{
      toFun := fun p ↦ ⟨C (coeff p 0), RingHom.mem_range.mpr ⟨coeff p 0, CRingHom_eq_C _⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun p q ↦ Subtype.ext (by simp [coeff_add, map_add]) },
      Subtype.ext (by
        change C (coeff (1 : OreExtension σ D) 0) = 1
        rw [← C_one, coeff_C]
        simp),
      fun x p ↦ ?_⟩
    rcases x with ⟨_, r, rfl⟩
    apply Subtype.ext
    change C (coeff (CRingHom r * p) 0) = CRingHom r * C (coeff p 0)
    rw [CRingHom_eq_C, coeff_C_mul, C_mul]
  have hle := Subring.jacobson_comap_le_of_hasLeftRetraction hret
  intro r hr
  rw [mem_jacobsonInterIdeal_iff] at hr
  have he_val : (e r : OreExtension σ D) = C r := CRingHom_eq_C r
  have hemem : e r ∈ Ring.jacobson R' :=
    hle (by rwa [Ideal.mem_comap, Subring.coe_subtype, he_val])
  exact (RingEquiv.mem_jacobson_iff e).mp hemem

/-! ### 3. Example 1 (`\label{ex1}`, Bedi–Ram Example 3.5, `main.tex:166-172`) -/

section Example1

variable (F S : Type*) [Field F] [Ring S] [Algebra F S]

/-- Componentwise scalar tower on `ℤ →₀ S` for `F` acting on `S`. -/
scoped instance instIsScalarTowerFinsuppPointwise :
    IsScalarTower F (ℤ →₀ S) (ℤ →₀ S) where
  smul_assoc c a b := by
    ext i
    simp [Finsupp.mul_apply]

/-- Componentwise scalar commutativity on `ℤ →₀ S` for `F` acting on `S`. -/
scoped instance instSMulCommClassFinsuppPointwise :
    SMulCommClass F (ℤ →₀ S) (ℤ →₀ S) where
  smul_comm c a b := by
    ext i
    simp [Finsupp.mul_apply]

/-- The bilateral right-shift ring automorphism $\sigma(\sum_i a_i) = \sum_i a_{i-1}$ on the
componentwise direct sum $\bigoplus_{i \in \mathbb{Z}} S$ (`ℤ →₀ S`) (`main.tex:167`). -/
noncomputable def bilateralShiftAut : (ℤ →₀ S) ≃+* (ℤ →₀ S) where
  toFun a := a.equivMapDomain (Equiv.addRight (1 : ℤ))
  invFun a := a.equivMapDomain (Equiv.addRight (-1 : ℤ))
  left_inv a := by
    ext i
    simp [Finsupp.equivMapDomain_apply]
  right_inv a := by
    ext i
    simp [Finsupp.equivMapDomain_apply]
  map_mul' a b := by
    ext i
    simp [Finsupp.equivMapDomain_apply, Finsupp.mul_apply]
  map_add' a b := by
    ext i
    simp [Finsupp.equivMapDomain_apply]

@[simp]
theorem bilateralShiftAut_apply (a : ℤ →₀ S) (i : ℤ) :
    bilateralShiftAut S a i = a (i - 1) := by
  simp [bilateralShiftAut, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

@[simp]
theorem bilateralShiftAut_symm_apply (a : ℤ →₀ S) (i : ℤ) :
    (bilateralShiftAut S).symm a i = a (i + 1) := by
  simp [bilateralShiftAut, Finsupp.equivMapDomain_apply]

private theorem bilateralShiftAut_smul (c : F) (a : ℤ →₀ S) :
    bilateralShiftAut S (c • a) = c • bilateralShiftAut S a := by
  ext i
  simp

/-- The Dorroh-extended bilateral shift automorphism $\sigma^\#$ on
$R^\# = \mathrm{Unitization}\ F\ (\mathbb{Z} \to_0 S)$ for Example 1 (`main.tex:166-172`). -/
noncomputable def example1Aut :
    Unitization F (ℤ →₀ S) ≃ₐ[F] Unitization F (ℤ →₀ S) :=
  dorrohAut (bilateralShiftAut S) (bilateralShiftAut_smul F S)

private theorem example1Aut_iterate_fst (k : ℕ) (x : Unitization F (ℤ →₀ S)) :
    (((example1Aut F S).toAlgHom :
      Unitization F (ℤ →₀ S) → Unitization F (ℤ →₀ S))^[k] x).fst = x.fst := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', AlgEquiv.coe_toAlgHom]
    exact ih

private theorem example1Aut_iterate_snd (k : ℕ) (x : Unitization F (ℤ →₀ S)) (i : ℤ) :
    (((example1Aut F S).toAlgHom :
      Unitization F (ℤ →₀ S) → Unitization F (ℤ →₀ S))^[k] x).snd i = x.snd (i - k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (bilateralShiftAut S
      (((example1Aut F S).toAlgHom :
        Unitization F (ℤ →₀ S) → Unitization F (ℤ →₀ S))^[k] x).snd) i = _
    rw [bilateralShiftAut_apply, ih]
    congr 1
    push_cast
    ring

/-- Support predicate used to track the rightward shift of coefficient supports in Example 1. -/
private def HasShiftedSupport (L U : ℤ)
    (p : OreExtension (example1Aut F S).toAlgHom 0) : Prop :=
  ∀ d : ℕ, (coeff p d).fst = 0 ∧ ∀ i : ℤ, (coeff p d).snd i ≠ 0 → L ≤ i ∧ i ≤ U

private theorem hasShiftedSupport_factor {a : ℤ →₀ S} {m n : ℤ}
    (ha : ∀ i : ℤ, a i ≠ 0 → m ≤ i ∧ i ≤ n)
    (g : OreExtension (example1Aut F S).toAlgHom 0) :
    coeff ((C (Unitization.inr a) * X) * g) 0 = 0 ∧
      HasShiftedSupport F S m n ((C (Unitization.inr a) * X) * g) := by
  have hcoeff : ∀ d : ℕ, coeff ((C (Unitization.inr a) * X) * g) d =
      if d = 0 then 0
      else Unitization.inr a * example1Aut F S (coeff g (d - 1)) := by
    intro d
    rw [coeff_mul_zero_derivation]
    have hcx : ∀ j : ℕ, coeff (C (Unitization.inr a) *
        (X : OreExtension (example1Aut F S).toAlgHom 0)) j =
        if j = 1 then Unitization.inr a else 0 := fun j ↦ by
      rw [coeff_C_mul, coeff_X]
      split_ifs <;> simp
    cases d with
    | zero =>
      simp [hcx]
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single (1, d)]
      · simp [hcx]
      · intro ij hij hne
        have h1 : ij.1 ≠ 1 := by
          intro h1
          apply hne
          have hsum := Finset.mem_antidiagonal.mp hij
          exact Prod.ext h1 (by omega)
        simp [hcx, h1]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr (by omega))
  refine ⟨by simp [hcoeff], fun d ↦ ?_⟩
  rw [hcoeff d]
  split_ifs with hd
  · exact ⟨rfl, fun i hi ↦ (hi rfl).elim⟩
  · refine ⟨by simp, fun i hi ↦ ?_⟩
    have hmul : (Unitization.inr a * example1Aut F S (coeff g (d - 1))).snd i =
        (example1Aut F S (coeff g (d - 1))).fst • a i +
          a i * (example1Aut F S (coeff g (d - 1))).snd i := by
      change ((0 : F) • (example1Aut F S (coeff g (d - 1))).snd +
        (example1Aut F S (coeff g (d - 1))).fst • a +
        a * (example1Aut F S (coeff g (d - 1))).snd) i = _
      simp [Finsupp.mul_apply]
    rw [hmul] at hi
    apply ha i
    intro hai
    rw [hai, smul_zero, zero_mul, add_zero] at hi
    exact hi rfl

private theorem hasShiftedSupport_mul {m n L : ℤ}
    {w u : OreExtension (example1Aut F S).toAlgHom 0}
    (hw0 : coeff w 0 = 0) (hw : HasShiftedSupport F S m n w)
    (hu : HasShiftedSupport F S L n u) :
    HasShiftedSupport F S (L + 1) n (w * u) := by
  intro d
  rw [coeff_mul_zero_derivation]
  have hterm_fst : ∀ ij ∈ Finset.antidiagonal d,
      (coeff w ij.1 * ((example1Aut F S).toAlgHom : _ → _)^[ij.1] (coeff u ij.2)).fst = 0 := by
    intro ij _
    rw [Unitization.fst_mul, (hw ij.1).1, zero_mul]
  constructor
  · rw [← Unitization.fstHom_apply, map_sum]
    exact Finset.sum_eq_zero fun ij hij ↦ hterm_fst ij hij
  · intro i hi
    have hsum_snd : (∑ ij ∈ Finset.antidiagonal d,
        coeff w ij.1 * ((example1Aut F S).toAlgHom : _ → _)^[ij.1] (coeff u ij.2)).snd i =
        ∑ ij ∈ Finset.antidiagonal d,
          (coeff w ij.1 *
            ((example1Aut F S).toAlgHom : _ → _)^[ij.1] (coeff u ij.2)).snd i := by
      rw [← Unitization.sndHom_apply (S := F), map_sum, ← Finsupp.applyAddHom_apply, map_sum]
      rfl
    rw [hsum_snd] at hi
    obtain ⟨ij, _, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hij1_pos : 1 ≤ ij.1 := by
      by_contra hlt
      have h0 : ij.1 = 0 := by omega
      rw [h0, hw0, zero_mul] at hij_ne
      exact hij_ne rfl
    have hprod_snd :
        (coeff w ij.1 *
          ((example1Aut F S).toAlgHom : _ → _)^[ij.1] (coeff u ij.2)).snd i =
        (coeff w ij.1).snd i * (coeff u ij.2).snd (i - ij.1) := by
      have hf1 : (coeff w ij.1).fst = 0 := (hw ij.1).1
      have hf2 : (((example1Aut F S).toAlgHom : _ → _)^[ij.1] (coeff u ij.2)).fst = 0 := by
        rw [example1Aut_iterate_fst, (hu ij.2).1]
      rw [Unitization.snd_mul, hf1, hf2, zero_smul, zero_smul, add_zero, zero_add,
        Finsupp.mul_apply, example1Aut_iterate_snd]
    rw [hprod_snd] at hij_ne
    have hw_ne : (coeff w ij.1).snd i ≠ 0 := left_ne_zero_of_mul hij_ne
    have hu_ne : (coeff u ij.2).snd (i - ij.1) ≠ 0 := right_ne_zero_of_mul hij_ne
    have hwi := (hw ij.1).2 i hw_ne
    have hui := (hu ij.2).2 (i - ij.1) hu_ne
    exact ⟨by omega, hwi.2⟩

/-- **Example 1 nilpotency (`\label{ex1}`, `main.tex:170`)**: if `a : ℤ →₀ S` is supported in
`[m, n]` (`m ≤ n`), then every `(n - m + 2)`-fold product of elements of
`(C (Unitization.inr a) * X) * R#[x; σ#, 0]` equals `0`. -/
theorem example1_prod_eq_zero_of_support_subset {a : ℤ →₀ S} {m n : ℤ} (hmn : m ≤ n)
    (ha : ∀ i : ℤ, a i ≠ 0 → m ≤ i ∧ i ≤ n)
    (g : Fin ((n - m).toNat + 2) → OreExtension (example1Aut F S).toAlgHom 0) :
    (List.ofFn (fun r ↦ (C (Unitization.inr a) * X) * g r)).prod = 0 := by
  have hshift : ∀ (t : ℕ) (h : Fin (t + 1) → OreExtension (example1Aut F S).toAlgHom 0),
      HasShiftedSupport F S (m + t) n
        (List.ofFn (fun r ↦ (C (Unitization.inr a) * X) * h r)).prod := by
    intro t
    induction t with
    | zero =>
      intro h
      simp only [Nat.cast_zero, add_zero, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one]
      exact (hasShiftedSupport_factor F S ha (h 0)).2
    | succ t ih =>
      intro h
      rw [List.ofFn_succ, List.prod_cons]
      have h1 := hasShiftedSupport_factor F S ha (h 0)
      have h2 := ih (fun r ↦ h r.succ)
      have h3 := hasShiftedSupport_mul F S h1.1 h1.2 h2
      simpa only [Nat.cast_succ, add_assoc] using h3
  have hfinal := hshift ((n - m).toNat + 1) g
  apply OreExtension.ext
  intro d
  rw [coeff_zero]
  apply Unitization.ext
  · exact (hfinal d).1
  · ext i
    by_contra hi
    have hbounds := (hfinal d).2 i hi
    omega

/-- In Example 1 (`\label{ex1}`, `main.tex:168-170`), every element of
$R = \bigoplus_{i \in \mathbb{Z}} S_i$ lies in
$K = \{r \in R^\# \mid r x \in J(R^\#[x;\sigma^\#,0])\}$. -/
theorem example1_inr_mem_shiftedJacobsonLeftIdeal (a : ℤ →₀ S) :
    Unitization.inr a ∈ shiftedJacobsonLeftIdeal (example1Aut F S).toAlgHom 0 := by
  rw [mem_shiftedJacobsonLeftIdeal_iff]
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hsupp : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha0
    let m : ℤ := a.support.min' hsupp
    let n : ℤ := a.support.max' hsupp
    have hmn : m ≤ n := Finset.min'_le a.support n (Finset.max'_mem a.support hsupp)
    have ha : ∀ i : ℤ, a i ≠ 0 → m ≤ i ∧ i ≤ n := fun i hi ↦
      ⟨Finset.min'_le a.support i (Finsupp.mem_support_iff.mpr hi),
       Finset.le_max' a.support i (Finsupp.mem_support_iff.mpr hi)⟩
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
    let N : ℕ := (n - m).toNat + 2
    refine ⟨N + 1, ?_⟩
    have hpow : ((C (Unitization.inr a) * X) * y) ^ N = 0 := by
      have hlist : (List.ofFn (fun _ : Fin N ↦ (C (Unitization.inr a) * X) * y)).prod =
          ((C (Unitization.inr a) * X) * y) ^ N := by
        rw [List.ofFn_const, List.prod_replicate]
      rw [← hlist]
      exact example1_prod_eq_zero_of_support_subset F S hmn ha (fun _ ↦ y)
    have hshift_pow : ∀ k : ℕ, (y * (C (Unitization.inr a) * X)) ^ (k + 1) =
        y * ((C (Unitization.inr a) * X) * y) ^ k * (C (Unitization.inr a) * X) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        noncomm_ring
    rw [hshift_pow N, hpow, mul_zero, zero_mul]

/-- The surjective coordinate projection `Unitization F (ℤ →₀ S) →+* S` at index `0`. -/
private def example1CoordZeroHom : Unitization F (ℤ →₀ S) →+* S where
  toFun x := algebraMap F S x.fst + x.snd 0
  map_one' := by simp
  map_mul' x y := by
    change algebraMap F S (x.fst * y.fst) +
        (x.fst • y.snd + y.fst • x.snd + x.snd * y.snd) 0 =
      (algebraMap F S x.fst + x.snd 0) * (algebraMap F S y.fst + y.snd 0)
    simp only [map_mul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mul_apply,
      Algebra.smul_def]
    rw [Algebra.commutes y.fst (x.snd 0)]
    noncomm_ring
  map_zero' := by simp
  map_add' x y := by
    simp only [Unitization.fst_add, map_add, Unitization.snd_add, Finsupp.add_apply]
    abel

private theorem example1CoordZeroHom_surjective :
    Function.Surjective (example1CoordZeroHom F S) := fun s ↦
  ⟨Unitization.inr (Finsupp.single 0 s), by simp [example1CoordZeroHom]⟩

/-- If `s ∉ Ring.jacobson S`, then `Unitization.inr (Finsupp.single 0 s)` does not lie in
$J(R^\#[x;\sigma^\#,0]) \cap R^\#$. -/
theorem example1_inr_single_notMem_jacobsonInterIdeal {s : S} (hs : s ∉ Ring.jacobson S) :
    Unitization.inr (Finsupp.single 0 s) ∉
      jacobsonInterIdeal (example1Aut F S).toAlgHom 0 := by
  intro hmem
  have hJ : Unitization.inr (Finsupp.single 0 s) ∈ Ring.jacobson (Unitization F (ℤ →₀ S)) :=
    jacobsonInterIdeal_le_jacobson (example1Aut F S).toAlgHom 0 hmem
  have hmap := map_mem_jacobson_of_surjective (example1CoordZeroHom F S)
    (example1CoordZeroHom_surjective F S) hJ
  have heval : example1CoordZeroHom F S (Unitization.inr (Finsupp.single 0 s)) = s := by
    simp [example1CoordZeroHom]
  rw [heval] at hmap
  exact hs hmap

/-- **Example 1 (`\label{ex1}`, `main.tex:166-172`)**: whenever $S$ is not Jacobson radical
($J(S) \neq S$), $J(R^\#[x;\sigma^\#,0]) \neq (J(R^\#[x;\sigma^\#,0]) \cap R^\#)[x;\sigma^\#,0]$:
specifically, there exists a polynomial $p \in J(R^\#[x;\sigma^\#,0])$ whose degree-$1$
coefficient does not lie in $J(R^\#[x;\sigma^\#,0]) \cap R^\#$. -/
theorem example1_jacobson_ne_coeff_extension (hS : Ring.jacobson S ≠ ⊤) :
    ∃ p : OreExtension (example1Aut F S).toAlgHom 0,
      p ∈ Ring.jacobson (OreExtension (example1Aut F S).toAlgHom 0) ∧
      coeff p 1 ∉ jacobsonInterIdeal (example1Aut F S).toAlgHom 0 := by
  have hex : ∃ s : S, s ∉ Ring.jacobson S := by
    by_contra hall
    push Not at hall
    exact hS (eq_top_iff.mpr fun s _ ↦ hall s)
  obtain ⟨s, hs⟩ := hex
  refine ⟨C (Unitization.inr (Finsupp.single 0 s)) * X,
    (mem_shiftedJacobsonLeftIdeal_iff.mp
      (example1_inr_mem_shiftedJacobsonLeftIdeal F S (Finsupp.single 0 s))), ?_⟩
  rw [coeff_C_mul, coeff_X]
  simp only [↓reduceIte, mul_one]
  exact example1_inr_single_notMem_jacobsonInterIdeal F S hs

/-- Concrete witness for Example 1 (`\label{ex1}`, `main.tex:166-172`) with $S = F$:
$C(\mathrm{inr}(e_0)) \cdot X \in J(R^\#[x;\sigma^\#,0])$ while
$\mathrm{inr}(e_0) \notin J(R^\#[x;\sigma^\#,0]) \cap R^\#$. -/
theorem example1_field_witness :
    (C (Unitization.inr (Finsupp.single (0 : ℤ) (1 : F))) *
      (X : OreExtension (example1Aut F F).toAlgHom 0)) ∈
        Ring.jacobson (OreExtension (example1Aut F F).toAlgHom 0) ∧
    Unitization.inr (Finsupp.single (0 : ℤ) (1 : F)) ∉
      jacobsonInterIdeal (example1Aut F F).toAlgHom 0 := by
  refine ⟨mem_shiftedJacobsonLeftIdeal_iff.mp
    (example1_inr_mem_shiftedJacobsonLeftIdeal F F (Finsupp.single 0 1)),
    example1_inr_single_notMem_jacobsonInterIdeal F F ?_⟩
  intro h1
  have hbot : Ring.jacobson F = ⊥ := by
    rw [Ring.jacobson_eq_sInf_isMaximal, eq_bot_iff]
    exact sInf_le Ideal.bot_isMaximal
  rw [hbot, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end Example1

/-! ### 4. Lemma 3 (`\label{l3}`, `main.tex:185-231`) and Ore Ideal Extensions -/

section Lemma3

private theorem monomial_mul_X_pow {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} (i d : ℕ) (a : R) :
    (monomial i a : OreExtension σ D) * X ^ d = monomial (i + d) a := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial]

private theorem coeff_mul_X_pow_add {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} (p : OreExtension σ D) (k d : ℕ) :
    coeff (p * X ^ d) (k + d) = coeff p k := by
  conv_lhs => rw [← sum_monomial_eq p, Finset.sum_mul, finsetSum_coeff]
  simp only [monomial_mul_X_pow, coeff_monomial, Nat.add_right_cancel_iff]
  by_cases hk : k ∈ p.toFinsupp.support
  · rw [Finset.sum_ite_eq' p.toFinsupp.support k, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
  · rw [Finset.sum_ite_eq' p.toFinsupp.support k, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    symm
    rw [coeff_def]
    exact Finsupp.notMem_support_iff.mp hk

private theorem coeff_mul_X_pow_of_lt {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} (p : OreExtension σ D) {j d : ℕ} (hjd : j < d) :
    coeff (p * X ^ d) j = 0 := by
  conv_lhs => rw [← sum_monomial_eq p, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [monomial_mul_X_pow, coeff_monomial, ite_eq_right_iff.mpr (by omega)]

private theorem coeff_mul_X_zero {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} (p : OreExtension σ D) :
    coeff (p * X) 0 = 0 := by
  simpa only [pow_one] using coeff_mul_X_pow_of_lt p (d := 1) Nat.one_pos

private theorem coeff_mul_X_succ {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} (p : OreExtension σ D) (k : ℕ) :
    coeff (p * X) (k + 1) = coeff p k := by
  simpa only [pow_one] using coeff_mul_X_pow_add p k 1

private theorem leadingCoeff_eq_of_le_of_ne_zero {F R : Type*} [CommSemiring F] [Semiring R]
    [Algebra F R] {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {p : OreExtension σ D} {n : ℕ}
    (hle : p.natDegree ≤ n) (hne : coeff p n ≠ 0) :
    p.leadingCoeff = coeff p n := by
  have hdeg : p.natDegree = n := le_antisymm hle (le_natDegree_of_ne_zero hne)
  rw [leadingCoeff_def, hdeg]

private theorem iterate_apply_symm_apply {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (σ : R ≃ₐ[F] R) (n : ℕ) (r : R) :
    (σ.toAlgHom : R → R)^[n] ((σ.symm : R → R)^[n] r) = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (σ.toAlgHom : R → R),
      Function.iterate_succ_apply' (σ.symm : R → R)]
    have hstep : (σ.toAlgHom : R → R) (σ (σ.symm ((σ.symm : R → R)^[n] r))) =
        (σ.toAlgHom : R → R) ((σ.symm : R → R)^[n] r) := by
      rw [AlgEquiv.apply_symm_apply]
    change (σ.toAlgHom : R → R)^[n]
        ((σ.toAlgHom : R → R) (σ.symm ((σ.symm : R → R)^[n] r))) = r
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    simpa only [AlgEquiv.coe_toAlgHom] using ih

private theorem add_mem_leadingCoeffJacobsonSet_of_natDegree_le {F R : Type*} [CommSemiring F]
    [Ring R] [Algebra F R] {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    {f g : OreExtension σ D} (hf : f ∈ Ring.jacobson (OreExtension σ D))
    (hg : g ∈ Ring.jacobson (OreExtension σ D)) (hdeg : f.natDegree ≤ g.natDegree) :
    f.leadingCoeff + g.leadingCoeff ∈ leadingCoeffJacobsonSet σ D := by
  by_cases h0 : f.leadingCoeff + g.leadingCoeff = 0
  · rw [h0]
    exact zero_mem_leadingCoeffJacobsonSet σ D
  · let d : ℕ := g.natDegree - f.natDegree
    let h : OreExtension σ D := f * X ^ d + g
    have hhJ : h ∈ Ring.jacobson (OreExtension σ D) :=
      add_mem (Ideal.mul_mem_right (X ^ d) _ hf) hg
    have hle : h.natDegree ≤ g.natDegree := by
      rw [natDegree_le_iff]
      intro i hi
      have hdle : d ≤ i := by omega
      have hdecomp : i = (i - d) + d := (Nat.sub_add_cancel hdle).symm
      have hfi : coeff (f * X ^ d) i = 0 := by
        rw [hdecomp, coeff_mul_X_pow_add]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_add, hfi, coeff_eq_zero_of_natDegree_lt hi, add_zero]
    have hcoeff : coeff h g.natDegree = f.leadingCoeff + g.leadingCoeff := by
      have hgdeg : g.natDegree = f.natDegree + d := by omega
      rw [coeff_add, hgdeg, coeff_mul_X_pow_add, ← hgdeg, leadingCoeff_def, leadingCoeff_def]
    have hlc : h.leadingCoeff = f.leadingCoeff + g.leadingCoeff := by
      rw [leadingCoeff_eq_of_le_of_ne_zero hle (hcoeff ▸ h0), hcoeff]
    exact mem_leadingCoeffJacobsonSet_iff.mpr ⟨h, hhJ, hlc⟩

/-- The set $A = \{\mathrm{lc}(f) \mid f \in J(R[x;\sigma,D])\}$ of all leading coefficients of
polynomials in $J(R[x;\sigma,D])$, packaged as a left ideal of $R$ (`main.tex:187,194-206`). -/
def leadingCoeffJacobsonIdeal {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) : Ideal R where
  carrier := leadingCoeffJacobsonSet σ D
  zero_mem' := zero_mem_leadingCoeffJacobsonSet σ D
  add_mem' {a b} ha hb := by
    rw [mem_leadingCoeffJacobsonSet_iff] at ha hb
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    rcases le_total f.natDegree g.natDegree with hle | hle
    · exact add_mem_leadingCoeffJacobsonSet_of_natDegree_le hf hg hle
    · rw [add_comm]
      exact add_mem_leadingCoeffJacobsonSet_of_natDegree_le hg hf hle
  smul_mem' r {a} ha := by
    rw [mem_leadingCoeffJacobsonSet_iff] at ha ⊢
    obtain ⟨f, hf, rfl⟩ := ha
    change ∃ h ∈ Ring.jacobson (OreExtension σ D), h.leadingCoeff = r * f.leadingCoeff
    by_cases h0 : r * f.leadingCoeff = 0
    · rw [h0]
      exact mem_leadingCoeffJacobsonSet_iff.mp (zero_mem_leadingCoeffJacobsonSet σ D)
    · let h : OreExtension σ D := C r * f
      have hhJ : h ∈ Ring.jacobson (OreExtension σ D) := Ideal.mul_mem_left _ (C r) hf
      have hle : h.natDegree ≤ f.natDegree := by
        rw [natDegree_le_iff]
        intro i hi
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hi, mul_zero]
      have hcoeff : coeff h f.natDegree = r * f.leadingCoeff := by
        rw [coeff_C_mul, leadingCoeff_def]
      have hlc : h.leadingCoeff = r * f.leadingCoeff := by
        rw [leadingCoeff_eq_of_le_of_ne_zero hle (hcoeff ▸ h0), hcoeff]
      exact ⟨h, hhJ, hlc⟩

theorem mem_leadingCoeffJacobsonIdeal_iff {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {a : R} :
    a ∈ leadingCoeffJacobsonIdeal σ D ↔
      ∃ f ∈ Ring.jacobson (OreExtension σ D), leadingCoeff f = a := by
  simp [leadingCoeffJacobsonIdeal, mem_leadingCoeffJacobsonSet_iff]

@[simp]
theorem coe_leadingCoeffJacobsonIdeal {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) :
    (leadingCoeffJacobsonIdeal σ D : Set R) = leadingCoeffJacobsonSet σ D := by
  ext a
  exact mem_leadingCoeffJacobsonIdeal_iff.trans mem_leadingCoeffJacobsonSet_iff.symm

/-- **Lemma 3, two-sidedness (`\label{l3}`, `main.tex:207-212`)**: when $\sigma$ is an
automorphism of $R$, `leadingCoeffJacobsonIdeal σ.toAlgHom D` is a two-sided ideal of $R$. -/
theorem lemma3_leadingCoeffJacobsonIdeal_isTwoSided {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R ≃ₐ[F] R) (D : SigmaDerivation σ.toAlgHom) :
    (leadingCoeffJacobsonIdeal σ.toAlgHom D).IsTwoSided where
  mul_mem_of_left {a} r ha := by
    rw [mem_leadingCoeffJacobsonIdeal_iff] at ha ⊢
    obtain ⟨f, hf, rfl⟩ := ha
    by_cases h0 : f.leadingCoeff * r = 0
    · rw [h0]
      exact mem_leadingCoeffJacobsonSet_iff.mp (zero_mem_leadingCoeffJacobsonSet σ.toAlgHom D)
    · let e : R := (σ.symm : R → R)^[f.natDegree] r
      let h : OreExtension σ.toAlgHom D := f * C e
      have hhJ : h ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
        Ideal.mul_mem_right (C e) _ hf
      have hle : h.natDegree ≤ f.natDegree := by
        calc h.natDegree ≤ f.natDegree + (C (σ := σ.toAlgHom) (δ := D) e).natDegree :=
              natDegree_mul_le f (C e)
          _ = f.natDegree := by rw [natDegree_C, add_zero]
      have hcoeff : coeff h f.natDegree = f.leadingCoeff * r := by
        have hmul := coeff_mul_degree_add_degree f (C (σ := σ.toAlgHom) (δ := D) e)
        rw [natDegree_C, add_zero, leadingCoeff_C, iterate_apply_symm_apply σ] at hmul
        exact hmul
      have hlc : h.leadingCoeff = f.leadingCoeff * r := by
        rw [leadingCoeff_eq_of_le_of_ne_zero hle (hcoeff ▸ h0), hcoeff]
      exact ⟨h, hhJ, hlc⟩

/-- Scoped two-sided ideal instance for `leadingCoeffJacobsonIdeal` when `σ` is an automorphism. -/
scoped instance instIsTwoSidedLeadingCoeffJacobsonIdeal {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R ≃ₐ[F] R) (D : SigmaDerivation σ.toAlgHom) :
    (leadingCoeffJacobsonIdeal σ.toAlgHom D).IsTwoSided :=
  lemma3_leadingCoeffJacobsonIdeal_isTwoSided σ D

private theorem isQSkew_one_units {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) :
    IsQSkewSigmaDerivation ((1 : Fˣ) : F) σ.toAlgHom D := by
  simpa only [Units.val_one, AlgEquiv.coe_toAlgHom] using
    isQSkewSigmaDerivation_one_of_commute (F := F) hcomm

private theorem coeff_qSkewScaleAlgEquiv_one {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) (f : OreExtension σ.toAlgHom D) (i : ℕ) :
    coeff (qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm) f) i = σ (coeff f i) := by
  let e := qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm)
  have hmon : ∀ k a, e (monomial k a) = monomial k (σ a) := fun k a ↦ by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    dsimp only [e]
    rw [qSkewScaleAlgEquiv_C, qSkewScaleAlgEquiv_X, inv_one, Units.val_one, one_smul,
      C_mul_X_pow_eq_monomial]
  change coeff (e f) i = σ (coeff f i)
  conv_lhs => rw [← sum_monomial_eq f, map_sum, finsetSum_coeff]
  simp only [hmon, coeff_monomial]
  by_cases hi : i ∈ f.toFinsupp.support
  · rw [Finset.sum_ite_eq' f.toFinsupp.support i, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
  · rw [Finset.sum_ite_eq' f.toFinsupp.support i, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    have h0 : coeff f i = 0 := by
      rw [coeff_def]
      exact Finsupp.notMem_support_iff.mp hi
    rw [h0, map_zero]

private theorem coeff_qSkewScaleAlgEquiv_one_symm {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) (f : OreExtension σ.toAlgHom D) (i : ℕ) :
    coeff ((qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm)).symm f) i =
      σ.symm (coeff f i) := by
  apply σ.injective
  rw [AlgEquiv.apply_symm_apply, ← coeff_qSkewScaleAlgEquiv_one hcomm, AlgEquiv.apply_symm_apply]

private theorem coeff_X_mul_sub_scale_mul_X {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) (f : OreExtension σ.toAlgHom D) (i : ℕ) :
    coeff ((X : OreExtension σ.toAlgHom D) * f -
        qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm) f * X) i =
      D (coeff f i) := by
  rw [coeff_sub]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero, coeff_mul_X_zero, sub_zero]
  | succ i =>
    rw [coeff_X_mul_succ, coeff_mul_X_succ, coeff_qSkewScaleAlgEquiv_one hcomm,
      AlgEquiv.coe_toAlgHom, add_sub_cancel_left]

/-- **Lemma 3, $\sigma$-stability (`\label{l3}`, `main.tex:214-218`)**: when $D \sigma = \sigma D$,
`leadingCoeffJacobsonIdeal σ.toAlgHom D` is closed under $\sigma$. -/
theorem lemma3_leadingCoeffJacobsonIdeal_mapsTo_sigma {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) {a : R}
    (ha : a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) :
    σ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D := by
  rw [mem_leadingCoeffJacobsonIdeal_iff] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  by_cases h0 : σ f.leadingCoeff = 0
  · rw [h0]
    exact zero_mem _
  · let e := qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm)
    let h : OreExtension σ.toAlgHom D := e f
    have hhJ : h ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
      (RingEquiv.mem_jacobson_iff e.toRingEquiv).mpr hf
    have hle : h.natDegree ≤ f.natDegree := by
      rw [natDegree_le_iff]
      intro i hi
      rw [coeff_qSkewScaleAlgEquiv_one hcomm, coeff_eq_zero_of_natDegree_lt hi, map_zero]
    have hcoeff : coeff h f.natDegree = σ f.leadingCoeff := by
      rw [coeff_qSkewScaleAlgEquiv_one hcomm, leadingCoeff_def]
    have hlc : h.leadingCoeff = σ f.leadingCoeff := by
      rw [leadingCoeff_eq_of_le_of_ne_zero hle (hcoeff ▸ h0), hcoeff]
    exact mem_leadingCoeffJacobsonIdeal_iff.mpr ⟨h, hhJ, hlc⟩

/-- **Lemma 3, $\sigma^{-1}$-stability (`\label{l3}`, `main.tex:214-218`)**: when
$D \sigma = \sigma D$, `leadingCoeffJacobsonIdeal σ.toAlgHom D` is closed under $\sigma^{-1}$. -/
theorem lemma3_leadingCoeffJacobsonIdeal_mapsTo_sigma_symm {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) {a : R}
    (ha : a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) :
    σ.symm a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D := by
  rw [mem_leadingCoeffJacobsonIdeal_iff] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  by_cases h0 : σ.symm f.leadingCoeff = 0
  · rw [h0]
    exact zero_mem _
  · let e := qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm)
    let h : OreExtension σ.toAlgHom D := e.symm f
    have hhJ : h ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
      (RingEquiv.mem_jacobson_iff e.symm.toRingEquiv).mpr hf
    have hle : h.natDegree ≤ f.natDegree := by
      rw [natDegree_le_iff]
      intro i hi
      rw [coeff_qSkewScaleAlgEquiv_one_symm hcomm, coeff_eq_zero_of_natDegree_lt hi, map_zero]
    have hcoeff : coeff h f.natDegree = σ.symm f.leadingCoeff := by
      rw [coeff_qSkewScaleAlgEquiv_one_symm hcomm, leadingCoeff_def]
    have hlc : h.leadingCoeff = σ.symm f.leadingCoeff := by
      rw [leadingCoeff_eq_of_le_of_ne_zero hle (hcoeff ▸ h0), hcoeff]
    exact mem_leadingCoeffJacobsonIdeal_iff.mpr ⟨h, hhJ, hlc⟩

/-- **Lemma 3, $D$-stability (`\label{l3}`, `main.tex:220-231`)**: when $D \sigma = \sigma D$,
`leadingCoeffJacobsonIdeal σ.toAlgHom D` is closed under $D$. -/
theorem lemma3_leadingCoeffJacobsonIdeal_mapsTo_deriv {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) {a : R}
    (ha : a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) :
    D a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D := by
  rw [mem_leadingCoeffJacobsonIdeal_iff] at ha
  obtain ⟨f, hf, rfl⟩ := ha
  by_cases h0 : D f.leadingCoeff = 0
  · rw [h0]
    exact zero_mem _
  · let e := qSkewScaleAlgEquiv (1 : Fˣ) (isQSkew_one_units hcomm)
    let h : OreExtension σ.toAlgHom D := X * f - e f * X
    have hhJ : h ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
      sub_mem (Ideal.mul_mem_left _ X hf)
        (Ideal.mul_mem_right X _ ((RingEquiv.mem_jacobson_iff e.toRingEquiv).mpr hf))
    have hle : h.natDegree ≤ f.natDegree := by
      rw [natDegree_le_iff]
      intro i hi
      rw [coeff_X_mul_sub_scale_mul_X hcomm, coeff_eq_zero_of_natDegree_lt hi, map_zero]
    have hcoeff : coeff h f.natDegree = D f.leadingCoeff := by
      rw [coeff_X_mul_sub_scale_mul_X hcomm, leadingCoeff_def]
    have hlc : h.leadingCoeff = D f.leadingCoeff := by
      rw [leadingCoeff_eq_of_le_of_ne_zero hle (hcoeff ▸ h0), hcoeff]
    exact mem_leadingCoeffJacobsonIdeal_iff.mpr ⟨h, hhJ, hlc⟩

/-- **Lemma 3 (`\label{l3}`, `main.tex:185-231`)**: Let $R$ be an $F$-algebra ring, $\sigma$ be an
$F$-algebra automorphism of $R$, and $D$ be a $\sigma$-derivation of $R$ with
$D \sigma = \sigma D$. Then the set $A = \{\mathrm{lc}(f) \mid f \in J(R[x;\sigma,D])\}$ of
leading coefficients is a two-sided $(\sigma, D)$-ideal of $R$ (closed under $\sigma$,
$\sigma^{-1}$, and $D$). -/
theorem lemma3_leadingCoeff_isSigmaDerivIdeal {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R ≃ₐ[F] R) (D : SigmaDerivation σ.toAlgHom)
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) :
    (leadingCoeffJacobsonIdeal σ.toAlgHom D).IsTwoSided ∧
      (∀ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D,
        σ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) ∧
      (∀ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D,
        σ.symm a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) ∧
      (∀ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D,
        D a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) :=
  ⟨lemma3_leadingCoeffJacobsonIdeal_isTwoSided σ D,
    fun _ ha ↦ lemma3_leadingCoeffJacobsonIdeal_mapsTo_sigma hcomm ha,
    fun _ ha ↦ lemma3_leadingCoeffJacobsonIdeal_mapsTo_sigma_symm hcomm ha,
    fun _ ha ↦ lemma3_leadingCoeffJacobsonIdeal_mapsTo_deriv hcomm ha⟩

/-- Bare-ring (`F = ℤ`) specialization of **Lemma 3 (`\label{l3}`, `main.tex:185-231`)**: for any
unital ring $R$, automorphism $\sigma$, and $\sigma$-derivation $D$ with $D \sigma = \sigma D$,
the leading coefficients of $J(R[x;\sigma,D])$ form a two-sided $(\sigma, D)$-ideal of $R$. -/
theorem lemma3_leadingCoeff_isSigmaDerivIdeal_ring {R : Type*} [Ring R]
    (σ : R ≃ₐ[ℤ] R) (D : SigmaDerivation σ.toAlgHom) (hcomm : ∀ a : R, D (σ a) = σ (D a)) :
    (leadingCoeffJacobsonIdeal σ.toAlgHom D).IsTwoSided ∧
      (∀ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D,
        σ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) ∧
      (∀ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D,
        σ.symm a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) ∧
      (∀ a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D,
        D a ∈ leadingCoeffJacobsonIdeal σ.toAlgHom D) :=
  lemma3_leadingCoeff_isSigmaDerivIdeal σ D hcomm

/-- For any left ideal `I` of `R` closed under `σ` and `D`, the set
$I[x;\sigma,D] = \{f \in R[x;\sigma,D] \mid \forall i,\; \mathrm{coeff}(f, i) \in I\}$
forms a left ideal of `OreExtension σ D` (`main.tex:160,181`). -/
def oreIdealExtension {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) (I : Ideal R)
    (hσ : ∀ a ∈ I, σ a ∈ I) (hD : ∀ a ∈ I, D a ∈ I) :
    Ideal (OreExtension σ D) where
  carrier := oreCoeffMemSet σ D (I : Set R)
  zero_mem' := by
    rw [mem_oreCoeffMemSet_iff]
    intro i
    rw [coeff_zero]
    exact zero_mem I
  add_mem' {f g} hf hg := by
    rw [mem_oreCoeffMemSet_iff] at hf hg ⊢
    intro i
    rw [coeff_add]
    exact add_mem (hf i) (hg i)
  smul_mem' p {f} hf := by
    rw [mem_oreCoeffMemSet_iff]
    have hmul : ∀ (q : OreExtension σ D) (g : OreExtension σ D),
        (∀ i : ℕ, coeff g i ∈ I) → ∀ i : ℕ, coeff (q * g) i ∈ I := by
      intro q
      induction q using TauCeti.OreExtension.induction_on_mul with
      | C r =>
        intro g hg i
        rw [coeff_C_mul]
        exact Ideal.mul_mem_left I r (hg i)
      | X =>
        intro g hg i
        cases i with
        | zero =>
          rw [coeff_X_mul_zero]
          exact hD _ (hg 0)
        | succ i =>
          rw [coeff_X_mul_succ]
          exact add_mem (hσ _ (hg i)) (hD _ (hg (i + 1)))
      | add p₁ p₂ ihp₁ ihp₂ =>
        intro g hg i
        rw [add_mul, coeff_add]
        exact add_mem (ihp₁ g hg i) (ihp₂ g hg i)
      | mul p₁ p₂ ihp₁ ihp₂ =>
        intro g hg i
        rw [mul_assoc]
        exact ihp₁ (p₂ * g) (ihp₂ g hg) i
    exact hmul p f (mem_oreCoeffMemSet_iff.mp hf)

theorem mem_oreIdealExtension_iff {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {I : Ideal R}
    {hσ : ∀ a ∈ I, σ a ∈ I} {hD : ∀ a ∈ I, D a ∈ I} {f : OreExtension σ D} :
    f ∈ oreIdealExtension σ D I hσ hD ↔ ∀ i : ℕ, coeff f i ∈ I := by
  simp [oreIdealExtension, mem_oreCoeffMemSet_iff]

@[simp]
theorem coe_oreIdealExtension {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) (I : Ideal R)
    (hσ : ∀ a ∈ I, σ a ∈ I) (hD : ∀ a ∈ I, D a ∈ I) :
    (oreIdealExtension σ D I hσ hD : Set (OreExtension σ D)) = oreCoeffMemSet σ D (I : Set R) := by
  ext f
  exact mem_oreIdealExtension_iff.trans mem_oreCoeffMemSet_iff.symm

/-- If `I` is a two-sided $(\sigma, D)$-ideal of `R`, then $I[x;\sigma,D]$ is a two-sided ideal of
$R[x;\sigma,D]$ (`main.tex:160,181`). -/
theorem oreIdealExtension_isTwoSided {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) (I : Ideal R) [I.IsTwoSided]
    (hσ : ∀ a ∈ I, σ a ∈ I) (hD : ∀ a ∈ I, D a ∈ I) :
    (oreIdealExtension σ D I hσ hD).IsTwoSided where
  mul_mem_of_left {f} p hf := by
    rw [mem_oreIdealExtension_iff] at hf ⊢
    intro i
    have hmul : f * p = ∑ k ∈ f.toFinsupp.support, C (coeff f k) * (X ^ k * p) := by
      conv_lhs => rw [← sum_monomial_eq f]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc]
    rw [hmul, finsetSum_coeff]
    refine Submodule.sum_mem I fun k _ ↦ ?_
    rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ I (hf k)

/-- Scoped two-sided ideal instance for `oreIdealExtension` when `I` is two-sided. -/
scoped instance instIsTwoSidedOreIdealExtension {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R →ₐ[F] R) (D : SigmaDerivation σ) (I : Ideal R) [I.IsTwoSided]
    (hσ : ∀ a ∈ I, σ a ∈ I) (hD : ∀ a ∈ I, D a ∈ I) :
    (oreIdealExtension σ D I hσ hD).IsTwoSided :=
  oreIdealExtension_isTwoSided σ D I hσ hD

end Lemma3

end Papers.arxiv_2405_16342
