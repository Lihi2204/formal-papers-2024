module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.RingTheory.RegularLocalRing.Intersection

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes

/-!
# Divisorial Valuations and Intersection Multiplicities

This module formalizes the algebraic-geometric preliminaries of Némethi and Veys on divisorial
valuations along prime divisors and intersection multiplicities of hypersurfaces along
codimension-two irreducible subvarieties on integral locally Noetherian schemes.

## Main declarations

* `Papers.«arxiv-2405.10898».divisorialVal`: vanishing order
  $\mathrm{val}_V(g) \in \mathbb{N}\infty$ of a regular section $g \in \Gamma(M, U)$ along a prime
  divisor $v \in \mathrm{CodimensionOnePoint}(M)$, taking value $\top$ at $0$.
* `Papers.«arxiv-2405.10898».stalkDivisorialVal`: local vanishing order
  $\mathrm{ord}_{V, P}(g) \in \mathbb{N}\infty$ of a germ $g \in \mathcal{O}_{M, P}$ at a point
  $P \in \overline{\{v\}}$, together with point-independence (`stalkDivisorialVal_germ_eq`),
  local defining-equation evaluation (`stalkDivisorialVal_eq_of_eq_pow_mul`), and valuation laws.
* `Papers.«arxiv-2405.10898».quotientDivisorialVal`: induced divisorial semivaluation on a quotient
  ring $R / I$ via a ring homomorphism into $\mathcal{O}_{M, \eta_V}$.
* `Papers.«arxiv-2405.10898».intersectionMult`: intersection multiplicity
  $\mathrm{mult}_Z(V, W) = \mathrm{length}_{\mathcal{O}_{M, Z}}(\mathcal{O}_{M, Z} / (f, g))$ in
  $\mathbb{N}\infty$ of two hypersurfaces along a codimension-two irreducible subvariety $Z$, its
  identification with residue-field vector-space dimension when finite
  (`intersectionMult_eq_finrank_of_ne_top`), its divergence criterion
  (`intersectionMult_eq_top_iff_of_prime`), symmetry, and additivity along a regular parameter
  (`intersectionMult_mul_right_of_notMem_sq`).

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section 1):
  * Subsection 1.1 (Divisorial valuations): `divisorialVal`, `stalkDivisorialVal`,
    `stalkDivisorialVal_germ_eq`, `stalkDivisorialVal_eq_of_eq_pow_mul`,
    `divisorialVal_zero`, `divisorialVal_one`, `divisorialVal_mul`, `divisorialVal_add_ge`,
    `divisorialVal_eq_top_iff`, `quotientDivisorialVal`, `quotientDivisorialVal_eq_top_iff`.
  * Subsection 1.2 (Intersection multiplicities): `intersectionMult`, `intersectionMult_comm`,
    `intersectionMult_eq_finrank_of_ne_top`, `intersectionMult_eq_top_iff_of_prime`,
    `intersectionMult_mul_right_of_notMem_sq`, `intersectionMult_span_parameters_eq_one`.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2405_10898

universe u

/-! ### 1.1 Divisorial valuations -/

section DivisorialValuation

variable {M : Scheme.{u}} [IsIntegral M] [IsLocallyNoetherian M]

omit [IsLocallyNoetherian M] in
private lemma algebraMap_stalk_germ_eq_germToFunctionField {U : M.Opens} {P : M} (hPU : P ∈ U)
    (g : Γ(M, U)) :
    let _ : Nonempty U := ⟨⟨P, hPU⟩⟩
    algebraMap (M.presheaf.stalk P) M.functionField (M.presheaf.germ U P hPU g) =
      M.germToFunctionField U g := by
  let _ : Nonempty U := ⟨⟨P, hPU⟩⟩
  change (M.presheaf.germ U P hPU ≫
    M.presheaf.stalkSpecializes (genericPoint_specializes P)) g =
    (M.germToFunctionField U) g
  rw [TopCat.Presheaf.germ_stalkSpecializes]

private lemma ord_functionField_pow (f : M.functionField) (hf : f ≠ 0) (a : ℕ) (x : M) :
    M.ord (f ^ a) x = (a : ℤ) * M.ord f x := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, M.ord_mul (pow_ne_zero n hf) hf, ih, Nat.cast_succ]
    ring

/-- The **divisorial valuation** $\mathrm{val}_V(g) \in \mathbb{N}\infty$ of a regular section
$g \in \Gamma(M, U)$ along a prime divisor represented by its generic point
$v : \mathrm{CodimensionOnePoint}\,M$ with $v \in U$, assigning $\top$ to $0$ and
$(M.\mathrm{ord}(g, v)).\mathrm{toNat}$ to nonzero sections. -/
noncomputable def divisorialVal (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U)
    (g : Γ(M, U)) : ℕ∞ := by
  classical
  let _ : Nonempty U := ⟨⟨v.1, hv⟩⟩
  exact if g = 0 then (⊤ : ℕ∞) else ↑(M.ord (M.germToFunctionField U g) v.1).toNat

/-- Definitional unfolding of `divisorialVal`. -/
theorem divisorialVal_def (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U)
    (g : Γ(M, U)) :
    let _ : Nonempty U := ⟨⟨v.1, hv⟩⟩
    divisorialVal v hv g = by
      classical
      exact if g = 0 then (⊤ : ℕ∞) else ↑(M.ord (M.germToFunctionField U g) v.1).toNat := by
  rfl

/-- Zero has divisorial valuation `⊤`. -/
@[simp]
theorem divisorialVal_zero (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U) :
    divisorialVal v hv (0 : Γ(M, U)) = ⊤ := by
  classical
  simp [divisorialVal]

/-- On an integral scheme, `divisorialVal v hv g = ⊤` if and only if `g = 0`. -/
@[simp]
theorem divisorialVal_eq_top_iff (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U)
    (g : Γ(M, U)) :
    divisorialVal v hv g = ⊤ ↔ g = 0 := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  · simp [divisorialVal, hg]

/-- The unit section `1` has divisorial valuation `0`. -/
@[simp]
theorem divisorialVal_one (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U) :
    divisorialVal v hv (1 : Γ(M, U)) = 0 := by
  classical
  let _ : Nonempty U := ⟨⟨v.1, hv⟩⟩
  have h1 : (1 : Γ(M, U)) ≠ 0 := one_ne_zero
  simp [divisorialVal, h1]

/-- Multiplicativity of `divisorialVal` on regular sections over an integral scheme. -/
theorem divisorialVal_mul (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U)
    (g₁ g₂ : Γ(M, U)) :
    divisorialVal v hv (g₁ * g₂) = divisorialVal v hv g₁ + divisorialVal v hv g₂ := by
  classical
  let _ : Nonempty U := ⟨⟨v.1, hv⟩⟩
  by_cases hg₁ : g₁ = 0
  · subst hg₁; simp
  by_cases hg₂ : g₂ = 0
  · subst hg₂; simp
  have hg₁₂ : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
  have hf₁ : M.germToFunctionField U g₁ ≠ 0 :=
    (map_ne_zero_iff _ (M.germToFunctionField_injective U)).mpr hg₁
  have hf₂ : M.germToFunctionField U g₂ ≠ 0 :=
    (map_ne_zero_iff _ (M.germToFunctionField_injective U)).mpr hg₂
  simp only [divisorialVal, ite_eq_right_iff.mpr fun h ↦ absurd h hg₁,
    ite_eq_right_iff.mpr fun h ↦ absurd h hg₂,
    ite_eq_right_iff.mpr fun h ↦ absurd h hg₁₂, map_mul]
  rw [M.ord_mul hf₁ hf₂]
  have h0₁ : 0 ≤ M.ord (M.germToFunctionField U g₁) v.1 :=
    Scheme.ord_germToFunctionField_nonneg g₁ hv
  have h0₂ : 0 ≤ M.ord (M.germToFunctionField U g₂) v.1 :=
    Scheme.ord_germToFunctionField_nonneg g₂ hv
  norm_cast
  omega

/-- Ultrametric inequality for `divisorialVal` along a discrete valuation divisor. -/
theorem divisorialVal_add_ge (v : CodimensionOnePoint M)
    [IsDiscreteValuationRing (M.presheaf.stalk v.1)] {U : M.Opens} (hv : v.1 ∈ U)
    (g₁ g₂ : Γ(M, U)) :
    min (divisorialVal v hv g₁) (divisorialVal v hv g₂) ≤ divisorialVal v hv (g₁ + g₂) := by
  classical
  let _ : Nonempty U := ⟨⟨v.1, hv⟩⟩
  by_cases hg₁ : g₁ = 0
  · subst hg₁; simp
  by_cases hg₂ : g₂ = 0
  · subst hg₂; simp
  by_cases hg₁₂ : g₁ + g₂ = 0
  · rw [hg₁₂, divisorialVal_zero]; exact le_top
  simp only [divisorialVal, ite_eq_right_iff.mpr fun h ↦ absurd h hg₁,
    ite_eq_right_iff.mpr fun h ↦ absurd h hg₂,
    ite_eq_right_iff.mpr fun h ↦ absurd h hg₁₂]
  have hord_eq : ∀ g : Γ(M, U),
      (M.ord (M.germToFunctionField U g) v.1).toNat =
        (Ring.ord (M.presheaf.stalk v.1) (M.presheaf.germ U v.1 hv g)).toNat := by
    intro g
    rw [← algebraMap_stalk_germ_eq_germToFunctionField hv g, Scheme.ord_algebraMap_stalk v.2,
      Int.toNat_natCast]
  rw [hord_eq g₁, hord_eq g₂, hord_eq (g₁ + g₂), map_add]
  set R := M.presheaf.stalk v.1
  set s₁ := M.presheaf.germ U v.1 hv g₁
  set s₂ := M.presheaf.germ U v.1 hv g₂
  have hs₁ : s₁ ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral (X := M) v.1 hv)).mpr hg₁
  have hs₂ : s₂ ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral (X := M) v.1 hv)).mpr hg₂
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n₁, u₁, hs₁_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs₁ hϖ
  obtain ⟨n₂, u₂, hs₂_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs₂ hϖ
  have hϖ_ord : Ring.ord R ϖ = 1 := by
    rw [Ring.ord, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    exact Ideal.length_quotient_eq_one (IsLocalRing.maximalIdeal R)
  have hord_pow_unit : ∀ (n : ℕ) (u : Rˣ),
      (Ring.ord R ((u : R) * ϖ ^ n)).toNat = n := by
    intro n u
    rw [Ring.ord_mul R (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hϖ.ne_zero)),
      Ring.ord_of_isUnit u.isUnit, zero_add,
      Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero), hϖ_ord, nsmul_eq_mul,
      mul_one, ENat.toNat_natCast]
  rw [hs₁_eq, hs₂_eq, hord_pow_unit n₁ u₁, hord_pow_unit n₂ u₂]
  set m := min n₁ n₂
  have hdvd : ϖ ^ m ∣ (u₁ : R) * ϖ ^ n₁ + (u₂ : R) * ϖ ^ n₂ := by
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ (min_le_left n₁ n₂)) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ (min_le_right n₁ n₂)) _
  obtain ⟨c, hc⟩ := hdvd
  have hsum_ne : ϖ ^ m * c ≠ 0 := by
    rw [← hc, ← hs₁_eq, ← hs₂_eq]
    change M.presheaf.germ U v.1 hv g₁ + M.presheaf.germ U v.1 hv g₂ ≠ 0
    rw [← map_add]
    exact (map_ne_zero_iff _ (germ_injective_of_isIntegral (X := M) v.1 hv)).mpr hg₁₂
  have hc_ne : c ≠ 0 := right_ne_zero_of_mul hsum_ne
  rw [hc, Ring.ord_mul R (mem_nonZeroDivisors_of_ne_zero hc_ne),
    Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero), hϖ_ord, nsmul_eq_mul, mul_one]
  obtain ⟨k, hk⟩ :=
    ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc_ne))
  rw [← hk, ← Nat.cast_add, ENat.toNat_natCast]
  exact ENat.natCast_le_natCast.mpr (Nat.le_add_right _ _)

/-- The **local vanishing order** $\mathrm{ord}_{V, P}(g) \in \mathbb{N}\infty$ of a germ
$g \in \mathcal{O}_{M, P}$ at a point $P \in \overline{\{v\}}$ (i.e. $v \rightsquigarrow P$). -/
noncomputable def stalkDivisorialVal (v : CodimensionOnePoint M) {P : M} (_hP : v.1 ⤳ P)
    (g : M.presheaf.stalk P) : ℕ∞ := by
  classical
  exact if g = 0 then (⊤ : ℕ∞)
    else ↑(M.ord (algebraMap (M.presheaf.stalk P) M.functionField g) v.1).toNat

/-- Definitional unfolding of `stalkDivisorialVal`. -/
theorem stalkDivisorialVal_def (v : CodimensionOnePoint M) {P : M} (hP : v.1 ⤳ P)
    (g : M.presheaf.stalk P) :
    stalkDivisorialVal v hP g =
      by classical exact if g = 0 then (⊤ : ℕ∞)
        else ↑(M.ord (algebraMap (M.presheaf.stalk P) M.functionField g) v.1).toNat := by
  rfl

/-- Zero has local vanishing order `⊤`. -/
@[simp]
theorem stalkDivisorialVal_zero (v : CodimensionOnePoint M) {P : M} (hP : v.1 ⤳ P) :
    stalkDivisorialVal v hP 0 = ⊤ := by
  classical
  simp [stalkDivisorialVal]

/-- On an integral scheme, `stalkDivisorialVal v hP g = ⊤` if and only if `g = 0`. -/
@[simp]
theorem stalkDivisorialVal_eq_top_iff (v : CodimensionOnePoint M) {P : M} (hP : v.1 ⤳ P)
    (g : M.presheaf.stalk P) :
    stalkDivisorialVal v hP g = ⊤ ↔ g = 0 := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  · simp [stalkDivisorialVal, hg]

/-- **Independence of base point $P \in V$**: for any regular section $g \in \Gamma(M, U)$ and any
point $P \in U$ lying in the closure $\overline{\{v\}}$, the local vanishing order of the germ of
$g$ at $P$ equals the divisorial valuation $\mathrm{val}_V(g)$. -/
theorem stalkDivisorialVal_germ_eq (v : CodimensionOnePoint M) {U : M.Opens} (hv : v.1 ∈ U)
    {P : M} (hPU : P ∈ U) (hP : v.1 ⤳ P) (g : Γ(M, U)) :
    stalkDivisorialVal v hP (M.presheaf.germ U P hPU g) = divisorialVal v hv g := by
  classical
  let _ : Nonempty U := ⟨⟨v.1, hv⟩⟩
  have hinj : Function.Injective (M.presheaf.germ U P hPU) :=
    germ_injective_of_isIntegral (X := M) P hPU
  by_cases hg : g = 0
  · subst hg; simp
  have hgerm : M.presheaf.germ U P hPU g ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg
  simp only [stalkDivisorialVal, divisorialVal, ite_eq_right_iff.mpr fun h ↦ absurd h hgerm,
    ite_eq_right_iff.mpr fun h ↦ absurd h hg]
  rw [algebraMap_stalk_germ_eq_germToFunctionField hPU g]

/-- **Local defining-function characterization**: if $h \in \mathcal{O}_{M, P}$ generates the
height-one prime ideal cutting out $V$ at $P$ and $g = h^a f$ with $f \notin (h)$, then
$\mathrm{ord}_{V, P}(g) = a$. -/
theorem stalkDivisorialVal_eq_of_eq_pow_mul (v : CodimensionOnePoint M) {P : M} (hP : v.1 ⤳ P)
    {h f g : M.presheaf.stalk P}
    (hh : (maximalIdeal (M.presheaf.stalk v.1)).comap (M.presheaf.stalkSpecializes hP).hom =
      Ideal.span {h})
    (hf : f ∉ Ideal.span {h}) (a : ℕ) (hg : g = h ^ a * f) :
    stalkDivisorialVal v hP g = a := by
  classical
  have hh_ne : h ≠ 0 := by
    rintro rfl
    let _ := (M.presheaf.stalkSpecializes hP).hom.toAlgebra
    have := Scheme.isLocalization_stalkSpecializes hP
    have hmax : maximalIdeal (M.presheaf.stalk v.1) = ⊥ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
        ((maximalIdeal (M.presheaf.stalk v.1)).comap (M.presheaf.stalkSpecializes hP).hom)
        (M.presheaf.stalk v.1), hh, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
    have hdim0 : ringKrullDim (M.presheaf.stalk v.1) ≤ 0 := by
      have hfield : IsField (M.presheaf.stalk v.1) :=
        IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax
      let _ : Field (M.presheaf.stalk v.1) := hfield.toField
      exact Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (M.presheaf.stalk v.1))
    rw [ringKrullDim_stalk_eq_coheight, v.2] at hdim0
    exact absurd hdim0 (by decide)
  have hf_ne : f ≠ 0 := fun hf0 ↦ hf (hf0 ▸ Ideal.zero_mem _)
  have hg_ne : g ≠ 0 := by rw [hg]; exact mul_ne_zero (pow_ne_zero a hh_ne) hf_ne
  rw [stalkDivisorialVal_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hg_ne, hg, map_mul, map_pow]
  have halg_h : algebraMap (M.presheaf.stalk P) M.functionField h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hh_ne
  have halg_f : algebraMap (M.presheaf.stalk P) M.functionField f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf_ne
  rw [M.ord_mul (pow_ne_zero a halg_h) halg_f, ord_functionField_pow _ halg_h,
    Scheme.ord_algebraMap_stalk_eq_one v.2 hP hh,
    (Scheme.ord_algebraMap_stalk_eq_zero_iff v.2 hP hf_ne).mpr (by rwa [hh])]
  simp

/-- Induced divisorial **semivaluation** on a quotient ring $R / I$ via a ring homomorphism
$\psi : R / I \to \mathcal{O}_{M, \eta_V}$ into the discrete valuation ring along a prime divisor
$V$ on $M$. -/
noncomputable def quotientDivisorialVal {R : Type*} [CommRing R] (I : Ideal R)
    (v : CodimensionOnePoint M) (ψ : (R ⧸ I) →+* M.presheaf.stalk v.1)
    (x : R ⧸ I) : ℕ∞ :=
  stalkDivisorialVal v specializes_rfl (ψ x)

/-- `quotientDivisorialVal` equals `⊤` if and only if the element vanishes in
$\mathcal{O}_{M, \eta_V}$ (i.e. vanishes along the corresponding irreducible component). -/
@[simp]
theorem quotientDivisorialVal_eq_top_iff {R : Type*} [CommRing R] (I : Ideal R)
    (v : CodimensionOnePoint M) (ψ : (R ⧸ I) →+* M.presheaf.stalk v.1)
    (x : R ⧸ I) :
    quotientDivisorialVal I v ψ x = ⊤ ↔ ψ x = 0 :=
  stalkDivisorialVal_eq_top_iff v specializes_rfl (ψ x)

end DivisorialValuation

/-! ### 1.2 Intersection multiplicities -/

section IntersectionMultiplicity

/-- Over a local `K`-algebra `R` whose residue field is canonically isomorphic to `K`, any
finite-length `R`-module has `Module.length R N = Module.finrank K N`. -/
private theorem length_eq_finrank_of_isResidueField {K R N : Type*} [Field K] [CommRing R]
    [Algebra K R] [IsLocalRing R] [AddCommGroup N] [Module R N] [Module K N]
    [IsScalarTower K R N] (hres : Function.Bijective (algebraMap K (ResidueField R)))
    (hfl : IsFiniteLength R N) :
    Module.length R N = ↑(Module.finrank K N) := by
  have hsimple_quot : ∀ (M : Submodule R N) (Q : Submodule R M),
      IsSimpleModule R (M ⧸ Q) → Module.finrank K (M ⧸ Q) = 1 := by
    intro M Q hS
    have := hS.nontrivial
    obtain ⟨m, hm⟩ := exists_ne (0 : M ⧸ Q)
    let f : R →ₗ[R] (M ⧸ Q) := LinearMap.toSpanSingleton R _ m
    have hf_surj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top]
      exact (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hbot ↦ hm <| by
        have h0 : f 1 = 0 := by
          rw [← Submodule.mem_bot R, ← hbot]
          exact ⟨1, rfl⟩
        simpa [f] using h0
    let kerI : Ideal R := LinearMap.ker f
    have hker_coat : IsCoatom kerI :=
      isSimpleModule_iff_isCoatom.mp
        (IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective f hf_surj))
    have hker_max : kerI.IsMaximal := Ideal.isMaximal_def.mpr hker_coat
    have hker_eq : LinearMap.ker f = maximalIdeal R := IsLocalRing.eq_maximalIdeal hker_max
    let eR : ResidueField R ≃ₗ[R] (M ⧸ Q) :=
      (Submodule.quotEquivOfEq (LinearMap.ker f) (maximalIdeal R) hker_eq).symm.trans
        (LinearMap.quotKerEquivOfSurjective f hf_surj)
    let eK : K ≃ₗ[K] (M ⧸ Q) :=
      { toFun := fun c ↦ eR (algebraMap K (ResidueField R) c)
        invFun := fun s ↦ (Equiv.ofBijective _ hres).symm (eR.symm s)
        left_inv := fun c ↦ by
          change (Equiv.ofBijective _ hres).symm
            (eR.symm (eR (algebraMap K (ResidueField R) c))) = c
          rw [eR.symm_apply_apply]
          exact (Equiv.ofBijective _ hres).symm_apply_apply c
        right_inv := fun s ↦ by
          change eR (algebraMap K (ResidueField R)
            ((Equiv.ofBijective _ hres).symm (eR.symm s))) = s
          have happ : algebraMap K (ResidueField R)
              ((Equiv.ofBijective _ hres).symm (eR.symm s)) = eR.symm s :=
            (Equiv.ofBijective _ hres).apply_symm_apply (eR.symm s)
          rw [happ, eR.apply_symm_apply]
        map_add' := fun c₁ c₂ ↦ by simp [map_add]
        map_smul' := fun c₁ c₂ ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul]
          rw [IsScalarTower.algebraMap_apply K R (ResidueField R) c₁,
            ← Algebra.smul_def, eR.map_smul, algebraMap_smul] }
    rw [← eK.finrank_eq, Module.finrank_self]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hfl)
  rw [← hn]
  suffices h : ∀ (m : ℕ) (M : Submodule R N),
      Module.length R M = m → Module.finrank K M = m by
    have htop_len : Module.length R (⊤ : Submodule R N) = n := by
      rw [(Submodule.topEquiv (R := R) (M := N)).length_eq, ← hn]
    have htop_fr : Module.finrank K (⊤ : Submodule R N) = Module.finrank K N :=
      (Submodule.topEquiv (R := K) (M := N)).finrank_eq
    rw [← htop_fr, h n ⊤ htop_len]
  intro m
  induction m with
  | zero =>
    intro M hm
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp hm
    exact Module.finrank_zero_of_subsingleton
  | succ k ih =>
    intro M hm
    have hpos : (0 : ℕ∞) < Module.length R M := by
      rw [hm]; exact Nat.cast_pos.mpr (Nat.succ_pos k)
    have hnt : Nontrivial M := Module.length_pos_iff.mp hpos
    have hflM : IsFiniteLength R M :=
      Module.length_ne_top_iff.mp (by rw [hm]; exact ENat.natCast_ne_top _)
    have hNoethM : IsNoetherian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hflM).1
    have hArtM : IsArtinian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hflM).2
    let proper : Set (Submodule R M) := {L | L ≠ ⊤}
    have hne_proper : proper.Nonempty := ⟨⊥, bot_ne_top⟩
    have hwf : WellFounded (fun A B : Submodule R M ↦ B < A) := wellFounded_gt
    obtain ⟨Q, hQ_mem, hQ_max⟩ := hwf.has_min proper hne_proper
    have hQ_coat : IsCoatom Q := by
      refine ⟨hQ_mem, fun L hL ↦ ?_⟩
      by_contra hL_ne
      exact hQ_max L hL_ne hL
    have hQ_simp : IsSimpleModule R (M ⧸ Q) := isSimpleModule_iff_isCoatom.mpr hQ_coat
    have hQ_len1 : Module.length R (M ⧸ Q) = 1 := Module.length_eq_one_iff.mpr hQ_simp
    have hQ_fr1 : Module.finrank K (M ⧸ Q) = 1 := hsimple_quot M Q hQ_simp
    have hQ_len_add := Module.length_eq_add_of_exact Q.subtype Q.mkQ
      (Submodule.subtype_injective Q) (Submodule.mkQ_surjective Q) (LinearMap.exact_subtype_mkQ Q)
    rw [hQ_len1, hm, Nat.cast_succ] at hQ_len_add
    have hflQ : IsFiniteLength R Q :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr
        ⟨isNoetherian_of_injective Q.subtype Subtype.val_injective, isArtinian_submodule' Q⟩
    have hQ_len_k : Module.length R Q = k := by
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hflQ)
      rw [← hr] at hQ_len_add ⊢
      exact_mod_cast Nat.add_right_cancel (by exact_mod_cast hQ_len_add.symm : r + 1 = k + 1)
    let QN : Submodule R N := Q.map M.subtype
    have eQN : Q ≃ₗ[R] QN := Submodule.equivMapOfInjective M.subtype
      (LinearMap.ker_eq_bot.mp (Submodule.ker_subtype M)) Q
    have hQN_len : Module.length R QN = k := by rw [← eQN.length_eq, hQ_len_k]
    have hQ_fr_k : Module.finrank K Q = k := by
      have eQNK : Q ≃ₗ[K] QN := eQN.restrictScalars K
      rw [eQNK.finrank_eq, ih QN hQN_len]
    have hfin_Q : FiniteDimensional K Q := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : Subsingleton Q := Module.length_eq_zero_iff.mp hQ_len_k
        infer_instance
      · exact Module.finite_of_finrank_pos (by rw [hQ_fr_k]; exact hk)
    have hfin_quot : FiniteDimensional K (M ⧸ Q) :=
      Module.finite_of_finrank_pos (by omega)
    let _ : FiniteDimensional K (Q.restrictScalars K) := hfin_Q
    let _ : FiniteDimensional K (M ⧸ Q.restrictScalars K) := hfin_quot
    have hfin_M : FiniteDimensional K M :=
      Module.Finite.of_submodule_quotient (Q.restrictScalars K)
    have hfr := LinearMap.finrank_range_add_finrank_ker (Q.mkQ.restrictScalars K)
    have hrange_eq : LinearMap.range (Q.mkQ.restrictScalars K) = ⊤ :=
      Submodule.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ Submodule.mkQ_surjective Q x⟩
    rw [hrange_eq, finrank_top] at hfr
    have hker_eq : LinearMap.ker (Q.mkQ.restrictScalars K) = Q.restrictScalars K := by
      ext x; simp
    rw [hker_eq] at hfr
    have hker_fr : Module.finrank K (Q.restrictScalars K) = Module.finrank K Q := rfl
    rw [← hfr, hQ_fr1, hker_fr, hQ_fr_k, Nat.add_comm]

/-- The **intersection multiplicity**
$\mathrm{mult}_Z(V, W) = \mathrm{length}_{\mathcal{O}_{M, Z}}(\mathcal{O}_{M, Z} / (f, g))$ in
$\mathbb{N}\infty$ of two hypersurfaces defined by $f, g \in R = \mathcal{O}_{M, Z}$ along an
irreducible codimension-two subvariety $Z$. -/
noncomputable def intersectionMult {R : Type*} [CommRing R] (f g : R) : ℕ∞ :=
  Module.length R (R ⧸ Ideal.span {f, g})

/-- Definitional unfolding of `intersectionMult`. -/
theorem intersectionMult_def {R : Type*} [CommRing R] (f g : R) :
    intersectionMult f g = Module.length R (R ⧸ Ideal.span {f, g}) := by
  rfl

/-- Symmetry of intersection multiplicity in the two defining equations. -/
theorem intersectionMult_comm {R : Type*} [CommRing R] (f g : R) :
    intersectionMult f g = intersectionMult g f :=
  length_quotient_span_pair_comm f g

/-- When `intersectionMult f g` is finite over a local `K`-algebra $R$ with residue field $K$, it
equals the vector-space dimension $\dim_K(R / (f, g))$. -/
theorem intersectionMult_eq_finrank_of_ne_top {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] [IsLocalRing R]
    (hres : Function.Bijective (algebraMap K (ResidueField R)))
    {f g : R} (hfin : intersectionMult f g ≠ ⊤) :
    intersectionMult f g = ↑(Module.finrank K (R ⧸ Ideal.span {f, g})) :=
  length_eq_finrank_of_isResidueField hres (Module.length_ne_top_iff.mp hfin)

/-- Over a two-dimensional Noetherian local domain $R$, for a nonzero prime element $f$ (cutting
out an irreducible hypersurface through $Z$), $\mathrm{mult}_Z(V, W) = \top$ if and only if $f$
divides $g$ (i.e. $V$ is a component of $W$). -/
theorem intersectionMult_eq_top_iff_of_prime {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] (hd : ringKrullDim R = 2)
    {f : R} (hf0 : f ≠ 0) (hfp : (Ideal.span {f}).IsPrime) (g : R) :
    intersectionMult f g = ⊤ ↔ f ∣ g := by
  constructor
  · intro htop
    by_contra hdvd
    have hg : g ∉ Ideal.span {f} := by
      rwa [Ideal.mem_span_singleton]
    have hfl := isFiniteLength_quotient_span_pair_of_prime hd
      (mem_nonZeroDivisors_of_ne_zero hf0) hfp hg
    exact Module.length_ne_top_iff.mpr hfl htop
  · rintro ⟨c, rfl⟩
    have hspan : Ideal.span {f, f * c} = Ideal.span {f} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro x hx
        rcases hx with hx1 | hx2
        · rw [hx1]; exact Ideal.mem_span_singleton_self f
        · rw [hx2]; exact Ideal.mem_span_singleton.mpr ⟨c, rfl⟩
      · exact Ideal.span_mono (by simp)
    rw [intersectionMult_def, hspan]
    have hfm : f ∈ maximalIdeal R :=
      (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mp
        (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top hfp))
    have hd1 : ringKrullDim (R ⧸ Ideal.span {f}) = 1 :=
      ringKrullDim_quotient_span_singleton_eq_one hd hfm (mem_nonZeroDivisors_of_ne_zero hf0)
    have hpos : (0 : WithBot ℕ∞) < ringKrullDim (R ⧸ Ideal.span {f}) := by
      rw [hd1]
      exact zero_lt_one
    let _ : RingHomSurjective (Ideal.Quotient.mk (Ideal.span {f})) :=
      ⟨Ideal.Quotient.mk_surjective⟩
    let idSemi : (R ⧸ Ideal.span {f}) →ₛₗ[Ideal.Quotient.mk (Ideal.span {f})]
        (R ⧸ Ideal.span {f}) :=
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearMap.length_eq_of_bijective idSemi Function.bijective_id]
    exact length_self_eq_top_of_ringKrullDim_pos hpos

/-- Additivity of intersection multiplicity in the second argument when the first argument
$f \notin \mathfrak{m}_R^2$ is a regular parameter of a two-dimensional regular local ring. -/
theorem intersectionMult_mul_right_of_notMem_sq {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {f g h : R} (hf2 : f ∉ maximalIdeal R ^ 2) :
    intersectionMult f (g * h) = intersectionMult f g + intersectionMult f h :=
  length_quotient_span_pair_mul_eq_add_of_notMem_sq hd hf2

/-- Two parameters generating the maximal ideal $\mathfrak{m}_R$ of a local ring meet
transversally with intersection multiplicity `1`. -/
theorem intersectionMult_span_parameters_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    {x y : R} (hxy : Ideal.span {x, y} = maximalIdeal R) :
    intersectionMult x y = 1 := by
  rw [intersectionMult_def, hxy]
  exact Ideal.length_quotient_eq_one (maximalIdeal R)

end IntersectionMultiplicity

end Papers.arxiv_2405_10898
