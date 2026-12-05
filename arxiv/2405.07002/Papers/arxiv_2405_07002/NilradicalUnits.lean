module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v2, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2405_07002.Preliminaries

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Unit Group of Non-Reduced Finite $\mathbb{Z}$-Algebras (`arXiv:2405.07002`, Section 5)

Formalizes the unit-group reduction from a general commutative finite $\mathbb{Z}$-algebra $R$ to
its reduced quotient $R / \mathrm{Rad}(0)$ from Section 5 of Martin Kreuzer and Florian Walsh,
*Computing the unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`): the
canonical surjection $R^\times \to (R / \mathrm{Rad}(0))^\times$ with kernel $1 + \mathrm{Rad}(0)$,
lifting generating sets from quotients, the nilradical-power filtration algorithm, and the
Macaulay-basis generating theorems for $1 + \mathrm{Rad}(0)$.

## Main declarations

* `Papers.«arxiv-2405.07002».oneAddNilpotentUnit`,
  `Papers.«arxiv-2405.07002».oneAddIdealSubgroup`,
  `Papers.«arxiv-2405.07002».units_quotient_nilradical_surjective`,
  `Papers.«arxiv-2405.07002».units_quotient_nilradical_ker`,
  `Papers.«arxiv-2405.07002».units_quotient_factor_surjective`,
  `Papers.«arxiv-2405.07002».units_quotient_factor_ker`: canonical unit-group surjections and
  kernels modulo nilpotent ideals and nilradical powers.
* `Papers.«arxiv-2405.07002».submodule_span_of_quotient`,
  `Papers.«arxiv-2405.07002».subgroup_closure_of_quotient`,
  `Papers.«arxiv-2405.07002».oneAddMultiplicativeEquiv`,
  `Papers.«arxiv-2405.07002».oneAddIdealSubgroup_eq_closure_of_sq_eq_bot`: lifting generators
  through quotients and the additive-to-multiplicative isomorphism for square-zero ideals.
* `Papers.«arxiv-2405.07002».exists_nilradical_pow_eq_bot`,
  `Papers.«arxiv-2405.07002».unitGroup_generators_nilradical_filtration`,
  `Papers.«arxiv-2405.07002».unitGroup_generators_nilradical_filtration_of_ring_elems`:
  correctness of the nilradical-power filtration algorithm for computing generators of $R^\times$.
* `Papers.«arxiv-2405.07002».oneAddPowerGenerators`,
  `Papers.«arxiv-2405.07002».macaulayNilradicalGenerators`,
  `Papers.«arxiv-2405.07002».macaulayNilradicalPowerGenerators`,
  `Papers.«arxiv-2405.07002».one_add_nilradical_generated_of_sq_eq_bot`,
  `Papers.«arxiv-2405.07002».one_add_nilradical_generated_by_macaulay_powers`,
  `Papers.«arxiv-2405.07002».macaulayNilradicalPowerGenerators_finite`,
  `Papers.«arxiv-2405.07002».unitGroup_generated_by_reduced_and_macaulay_powers`: Macaulay-basis
  generators of $1 + \mathrm{Rad}(0)$ in the square-zero and arbitrary-nilpotency-index regimes.

## Source correspondence

* `unit_group_paper.tex`, Section 5 (`arXiv:2405.07002`):
  * Lemma (`\label{lemma:canonical_epi}`, lines 1013–1027):
    `units_quotient_nilradical_surjective`, `units_quotient_nilradical_ker`,
    `units_quotient_factor_surjective`, `units_quotient_factor_ker`.
  * Remark (lines 1035–1039) and square-zero discussion (lines 1042–1046):
    `submodule_span_of_quotient`, `subgroup_closure_of_quotient`, `oneAdd_mul_of_sq_eq_bot`,
    `oneAddMultiplicativeEquiv`, `oneAddIdealSubgroup_eq_closure_of_sq_eq_bot`.
  * Algorithm (`\label{alg:unit_group_gens}`, lines 1049–1082):
    `exists_nilradical_pow_eq_bot`, `unitGroup_generators_nilradical_filtration`,
    `unitGroup_generators_nilradical_filtration_of_ring_elems`.
  * Lemma (`\label{lemma:rad_Macaulay}`, lines 1087–1103):
    `one_add_nilradical_generated_of_sq_eq_bot`,
    `one_add_nilradical_generated_by_macaulay_powers`,
    `macaulayNilradicalPowerGenerators_finite`,
    `unitGroup_generated_by_reduced_and_macaulay_powers`.

## Formalization notes

* In `\label{lemma:rad_Macaulay}` (lines 1087–1103), the set
  $\{1 + \bar{t} \bar{f}_i \mid t \in \mathcal{G}, 1 \le i \le k\}$ generates $1 + \mathrm{Rad}(0)$
  when $\mathrm{Rad}(0)^2 = 0$, but need not generate $1 + \mathrm{Rad}(0)$ when
  $\mathrm{Rad}(0)^2 \ne 0$. The general statement holds for
  $\{1 + \bar{t} \bar{f}_{i_1} \cdots \bar{f}_{i_r} \mid 1 \le r < s, t \in \mathcal{G}\}$ where
  $\mathrm{Rad}(0)^s = 0$.
-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial

/-! ### The subgroup $1 + I$ and canonical unit epimorphisms -/

section CanonicalEpi

variable {R : Type*} [CommRing R]

/-- The unit `1 + x` in a commutative ring `R` associated to a nilpotent element `x`. -/
noncomputable def oneAddNilpotentUnit (x : R) (hx : IsNilpotent x) : Rˣ :=
  hx.isUnit_one_add.unit

@[simp]
theorem oneAddNilpotentUnit_coe (x : R) (hx : IsNilpotent x) :
    (oneAddNilpotentUnit x hx : R) = 1 + x :=
  hx.isUnit_one_add.unit_spec

/-- For an ideal `I ≤ nilradical R`, the subgroup `1 + I ≤ Rˣ` of units `1 + z` (`z ∈ I`). -/
def oneAddIdealSubgroup (I : Ideal R) (hI : I ≤ nilradical R) : Subgroup Rˣ where
  carrier := {u : Rˣ | ∃ z : I, u = oneAddNilpotentUnit z.1 (mem_nilradical.mp (hI z.2))}
  one_mem' := ⟨⟨0, I.zero_mem⟩, Units.ext (by simp)⟩
  mul_mem' := by
    rintro u v ⟨⟨x, hx⟩, rfl⟩ ⟨⟨y, hy⟩, rfl⟩
    refine ⟨⟨x + y + x * y, I.add_mem (I.add_mem hx hy) (I.mul_mem_left x hy)⟩, Units.ext ?_⟩
    simp only [Units.val_mul, oneAddNilpotentUnit_coe]; ring
  inv_mem' := by
    rintro u ⟨⟨x, hx⟩, hu⟩
    refine ⟨⟨-(u⁻¹ : Rˣ).val * x, I.mul_mem_left _ hx⟩, Units.ext ?_⟩
    have hinv : ((u⁻¹ : Rˣ) : R) * (1 + x) = 1 := by
      have h : (u : R) = 1 + x := by rw [hu, oneAddNilpotentUnit_coe]
      exact h ▸ u.inv_val
    simp only [oneAddNilpotentUnit_coe]
    calc ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * (1 + x) + -(u⁻¹ : Rˣ).val * x := by ring
      _ = 1 + -(u⁻¹ : Rˣ).val * x := by rw [hinv]

@[simp]
theorem mem_oneAddIdealSubgroup_iff (I : Ideal R) (hI : I ≤ nilradical R) (u : Rˣ) :
    u ∈ oneAddIdealSubgroup I hI ↔ (u : R) - 1 ∈ I :=
  ⟨fun ⟨⟨_, hz⟩, hu⟩ ↦ by simpa [hu, oneAddNilpotentUnit_coe] using hz,
   fun hu ↦ ⟨⟨(u : R) - 1, hu⟩, Units.ext (by simp [oneAddNilpotentUnit_coe])⟩⟩

/-- Existential characterization of membership in `oneAddIdealSubgroup I hI`. -/
theorem mem_oneAddIdealSubgroup_iff_exists (I : Ideal R) (hI : I ≤ nilradical R) (u : Rˣ) :
    u ∈ oneAddIdealSubgroup I hI ↔ ∃ z ∈ I, (u : R) = 1 + z := by
  rw [mem_oneAddIdealSubgroup_iff]
  exact ⟨fun hu ↦ ⟨(u : R) - 1, hu, by ring⟩, fun ⟨_, hz, hzu⟩ ↦ by simpa [hzu] using hz⟩

/-- Every element `1 + x` with `x ∈ I ≤ nilradical R` lies in `oneAddIdealSubgroup I hI`. -/
theorem oneAddNilpotentUnit_mem_oneAddIdealSubgroup {I : Ideal R} (hI : I ≤ nilradical R)
    {x : R} (hx : x ∈ I) :
    oneAddNilpotentUnit x (mem_nilradical.mp (hI hx)) ∈ oneAddIdealSubgroup I hI :=
  (mem_oneAddIdealSubgroup_iff I hI _).mpr (by simpa [oneAddNilpotentUnit_coe] using hx)

/-- If `I ≤ nilradical R` and `x` maps to a unit in `R ⧸ I`, then `x` is a unit in `R`. -/
theorem isUnit_of_isUnit_quotient_mk_of_le_nilradical {I : Ideal R} (hI : I ≤ nilradical R)
    {x : R} (hx : IsUnit (Ideal.Quotient.mk I x)) :
    IsUnit x := by
  rcases hx.exists_right_inv with ⟨y', hy'⟩
  rcases Ideal.Quotient.mk_surjective y' with ⟨y, rfl⟩
  have hxy : x * y - 1 ∈ I := by
    rw [← Ideal.Quotient.eq]; simpa [map_mul, map_one] using hy'
  exact isUnit_of_mul_isUnit_left
    (by simpa [add_sub_cancel] using (mem_nilradical.mp (hI hxy)).isUnit_one_add)

/-- For `I ≤ nilradical R`, `x ∈ R` is a unit iff its residue class in `R ⧸ I` is a unit. -/
theorem isUnit_quotient_mk_iff_of_le_nilradical {I : Ideal R} (hI : I ≤ nilradical R) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ IsUnit x :=
  ⟨isUnit_of_isUnit_quotient_mk_of_le_nilradical hI, fun hx ↦ hx.map (Ideal.Quotient.mk I)⟩

/-- For `I ≤ nilradical R`, `Rˣ →* (R ⧸ I)ˣ` is surjective. -/
theorem units_quotient_le_nilradical_surjective (I : Ideal R) (hI : I ≤ nilradical R) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom) := fun u ↦ by
  rcases Ideal.Quotient.mk_surjective (u : R ⧸ I) with ⟨x, hx⟩
  have hux : IsUnit x := isUnit_of_isUnit_quotient_mk_of_le_nilradical hI (hx.symm ▸ u.isUnit)
  exact ⟨hux.unit, Units.ext (by simpa using hx)⟩

/-- For `I ≤ nilradical R`, the kernel of `Rˣ →* (R ⧸ I)ˣ` is `oneAddIdealSubgroup I hI`. -/
theorem units_quotient_le_nilradical_ker (I : Ideal R) (hI : I ≤ nilradical R) :
    (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker = oneAddIdealSubgroup I hI := by
  ext u
  rw [MonoidHom.mem_ker, mem_oneAddIdealSubgroup_iff, Units.ext_iff]
  change Ideal.Quotient.mk I (u : R) = 1 ↔ (u : R) - 1 ∈ I
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

/-- The canonical projection induces a surjective homomorphism `Rˣ →* (R ⧸ nilradical R)ˣ`. -/
theorem units_quotient_nilradical_surjective :
    Function.Surjective (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom) :=
  units_quotient_le_nilradical_surjective (nilradical R) le_rfl

/-- The kernel of `Rˣ →* (R ⧸ nilradical R)ˣ` is `1 + nilradical R`. -/
theorem units_quotient_nilradical_ker :
    (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom).ker =
      oneAddIdealSubgroup (nilradical R) le_rfl :=
  units_quotient_le_nilradical_ker (nilradical R) le_rfl

/-- The image in `R ⧸ I` of any ideal `J ≤ nilradical R` lies in `nilradical (R ⧸ I)`. -/
theorem ideal_map_quotient_le_nilradical {I J : Ideal R} (hJ : J ≤ nilradical R) :
    J.map (Ideal.Quotient.mk I) ≤ nilradical (R ⧸ I) := fun _ hy ↦ by
  rcases Ideal.mem_image_of_mem_map_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective hy with ⟨x, hxJ, rfl⟩
  exact mem_nilradical.mpr ((mem_nilradical.mp (hJ hxJ)).map (Ideal.Quotient.mk I))

/-- For `I ≤ J ≤ nilradical R`, `Ideal.Quotient.factor hIJ` induces a surjection on units. -/
theorem units_quotient_factor_surjective {I J : Ideal R} (hIJ : I ≤ J) (hJ : J ≤ nilradical R) :
    Function.Surjective (Units.map (Ideal.Quotient.factor hIJ).toMonoidHom) := by
  have hcomp : Units.map (Ideal.Quotient.factor hIJ).toMonoidHom ∘
      Units.map (Ideal.Quotient.mk I).toMonoidHom =
      Units.map (Ideal.Quotient.mk J).toMonoidHom := by
    funext u; ext; simp
  exact Function.Surjective.of_comp (hcomp.symm ▸ units_quotient_le_nilradical_surjective J hJ)

/-- For `I ≤ J ≤ nilradical R`, the kernel of `(R ⧸ I)ˣ →* (R ⧸ J)ˣ` is `1 + J / I`. -/
theorem units_quotient_factor_ker {I J : Ideal R} (hIJ : I ≤ J) (hJ : J ≤ nilradical R) :
    (Units.map (Ideal.Quotient.factor hIJ).toMonoidHom).ker =
      oneAddIdealSubgroup (J.map (Ideal.Quotient.mk I)) (ideal_map_quotient_le_nilradical hJ) := by
  ext u
  rw [MonoidHom.mem_ker, mem_oneAddIdealSubgroup_iff, ← Ideal.Quotient.factor_ker hIJ,
    RingHom.mem_ker, map_sub, map_one, sub_eq_zero, Units.ext_iff]
  simp

/-- If `I ≤ J ≤ nilradical R` and `x̄ - 1 ∈ J / I` in `R ⧸ I`, then `x` is a unit in `R`. -/
theorem isUnit_of_quotient_mk_sub_one_mem {I J : Ideal R} (hIJ : I ≤ J) (hJ : J ≤ nilradical R)
    {x : R} (hx : Ideal.Quotient.mk I x - 1 ∈ J.map (Ideal.Quotient.mk I)) :
    IsUnit x := by
  rw [← Ideal.Quotient.factor_ker hIJ, RingHom.mem_ker, map_sub, map_one,
    Ideal.Quotient.factor_mk, sub_eq_zero] at hx
  exact isUnit_of_isUnit_quotient_mk_of_le_nilradical hJ (hx.symm ▸ isUnit_one)

end CanonicalEpi

/-! ### Lifting generating sets from quotients and square-zero ideals -/

section QuotientGenerators

/-- If the residue classes of `A ⊆ M` generate `M ⧸ N` and `B ⊆ N` generates `N` as an
`S`-module, then `A ∪ B` generates `M`. -/
theorem submodule_span_of_quotient {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    (N : Submodule S M) (A : Set M) (B : Set N)
    (hA : Submodule.span S (N.mkQ '' A) = ⊤)
    (hB : Submodule.span S ((Subtype.val '' B) : Set M) = N) :
    Submodule.span S (A ∪ Subtype.val '' B) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmk : N.mkQ x ∈ (Submodule.span S A).map N.mkQ := by
    rw [Submodule.map_span, hA]; exact Submodule.mem_top
  rcases hmk with ⟨a, ha, hax⟩
  have hdiff : x - a ∈ N := by
    rw [← Submodule.ker_mkQ N, LinearMap.mem_ker, map_sub, hax, sub_self]
  have hx_eq : x = (x - a) + a := by abel
  rw [hx_eq]
  exact Submodule.add_mem _ (le_trans hB.ge (Submodule.span_mono Set.subset_union_right) hdiff)
    (Submodule.span_mono Set.subset_union_left ha)

/-- For `φ : G →* H`, if `φ '' A` generates `H` and `φ.ker ≤ Subgroup.closure B`, then `A ∪ B`
generates `G`. -/
theorem subgroup_closure_of_quotient {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (A B : Set G)
    (hA : Subgroup.closure (φ '' A) = ⊤) (hB : φ.ker ≤ Subgroup.closure B) :
    Subgroup.closure (A ∪ B) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hfg : φ g ∈ (Subgroup.closure A).map φ := by
    rw [MonoidHom.map_closure, hA]; exact Subgroup.mem_top _
  rcases hfg with ⟨a, ha, hag⟩
  have hker : g * a⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hag, mul_inv_cancel]
  simpa [mul_assoc] using Subgroup.mul_mem _
    (Subgroup.closure_mono Set.subset_union_right (hB hker))
    (Subgroup.closure_mono Set.subset_union_left ha)

variable {R : Type*} [CommRing R]

/-- Any ideal `I` with `I ^ s = ⊥` is contained in `nilradical R`. -/
theorem le_nilradical_of_pow_eq_bot {I : Ideal R} {s : ℕ} (hs : I ^ s = ⊥) :
    I ≤ nilradical R := fun x hx ↦ mem_nilradical.mpr ⟨s, by
  have hpow : x ^ s ∈ I ^ s := Ideal.pow_mem_pow hx s
  rwa [hs, Ideal.mem_bot] at hpow⟩

/-- When `I ^ 2 = ⊥`, multiplication in `1 + I` coincides with addition in `I`. -/
theorem oneAdd_mul_of_sq_eq_bot {I : Ideal R} (hsq : I ^ 2 = ⊥) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I) :
    (1 + x) * (1 + y) = 1 + (x + y) := by
  have hxy : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  rw [hsq, Ideal.mem_bot] at hxy
  calc (1 + x) * (1 + y) = 1 + (x + y) + x * y := by ring
    _ = 1 + (x + y) := by rw [hxy, add_zero]

/-- When `I ^ 2 = ⊥`, `x ↦ 1 + x` is a group isomorphism `Multiplicative I ≃* 1 + I`. -/
noncomputable def oneAddMultiplicativeEquiv (I : Ideal R) (hsq : I ^ 2 = ⊥) :
    Multiplicative I ≃* oneAddIdealSubgroup I (le_nilradical_of_pow_eq_bot hsq) where
  toFun x :=
    ⟨oneAddNilpotentUnit (Multiplicative.toAdd x).1
        (mem_nilradical.mp (le_nilradical_of_pow_eq_bot hsq (Multiplicative.toAdd x).2)),
      oneAddNilpotentUnit_mem_oneAddIdealSubgroup _ (Multiplicative.toAdd x).2⟩
  invFun u := Multiplicative.ofAdd ⟨(u.1 : R) - 1, (mem_oneAddIdealSubgroup_iff I _ u.1).mp u.2⟩
  left_inv _ := by apply Multiplicative.toAdd.injective; ext; simp
  right_inv _ := by ext; simp
  map_mul' x y := by
    ext
    exact (oneAdd_mul_of_sq_eq_bot hsq (Multiplicative.toAdd x).2
      (Multiplicative.toAdd y).2).symm

@[simp]
theorem oneAddMultiplicativeEquiv_apply_val (I : Ideal R) (hsq : I ^ 2 = ⊥)
    (x : Multiplicative I) :
    ((oneAddMultiplicativeEquiv I hsq x : Rˣ) : R) = 1 + (Multiplicative.toAdd x : I).1 :=
  oneAddNilpotentUnit_coe _ (mem_nilradical.mp (le_nilradical_of_pow_eq_bot hsq
    (Multiplicative.toAdd x).2))

/-- If `I ^ 2 = ⊥` and `T ⊆ I` generates `I` as a `ℤ`-module, then `{1 + t | t ∈ T}` generates
`oneAddIdealSubgroup I _`. -/
theorem oneAddIdealSubgroup_eq_closure_of_sq_eq_bot {I : Ideal R} (hsq : I ^ 2 = ⊥)
    {T : Set R} (hTI : T ⊆ (I : Set R)) (hspan : Submodule.span ℤ T = I.restrictScalars ℤ) :
    Subgroup.closure {u : Rˣ | ∃ t ∈ T, (u : R) = 1 + t} =
      oneAddIdealSubgroup I (le_nilradical_of_pow_eq_bot hsq) := by
  set S : Set Rˣ := {u : Rˣ | ∃ t ∈ T, (u : R) = 1 + t}
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rw [Subgroup.closure_le]
    rintro u ⟨t, ht, htu⟩
    exact (mem_oneAddIdealSubgroup_iff I _ u).mpr (by simpa [htu] using hTI ht)
  have hz : (u : R) - 1 ∈ Submodule.span ℤ T := by
    rw [hspan]; exact (mem_oneAddIdealSubgroup_iff I _ u).mp hu
  set e := oneAddMultiplicativeEquiv I hsq
  have hmem : ∀ z ∈ Submodule.span ℤ T, ∀ hzI : z ∈ I,
      (e (Multiplicative.ofAdd ⟨z, hzI⟩) : Rˣ) ∈ Subgroup.closure S := by
    intro z hz_span
    induction hz_span using Submodule.span_induction with
    | mem t ht =>
      intro _
      exact Subgroup.subset_closure ⟨t, ht, oneAddMultiplicativeEquiv_apply_val ..⟩
    | zero =>
      intro _
      convert (Subgroup.closure S).one_mem
      ext
      simp [e]
    | add x y hx hy ihx ihy =>
      intro hxyI
      have hxI : x ∈ I := by rw [hspan] at hx; exact hx
      have hyI : y ∈ I := by rw [hspan] at hy; exact hy
      convert Subgroup.mul_mem _ (ihx hxI) (ihy hyI) using 1
      ext; exact (oneAdd_mul_of_sq_eq_bot hsq hxI hyI).symm
    | smul c x hx ihx =>
      intro hcxI
      have hxI : x ∈ I := by rw [hspan] at hx; exact hx
      convert Subgroup.zpow_mem _ (ihx hxI) c using 1
      exact congrArg (fun v : oneAddIdealSubgroup I _ ↦ (v : Rˣ))
        (map_zpow e (Multiplicative.ofAdd ⟨x, hxI⟩) c)
  have hu_eq : u = (e (Multiplicative.ofAdd ⟨(u : R) - 1,
      (mem_oneAddIdealSubgroup_iff I _ u).mp hu⟩) : Rˣ) := by ext; simp [e]
  exact hu_eq ▸ hmem _ hz _

end QuotientGenerators

/-! ### Nilpotency of the nilradical and the nilradical-filtration algorithm -/

section NilradicalFiltration

variable {R : Type*} [CommRing R]

/-- In any commutative Noetherian ring `R`, `nilradical R ^ s = ⊥` for some `s ≥ 1`. -/
theorem exists_nilradical_pow_eq_bot [IsNoetherianRing R] :
    ∃ s : ℕ, 1 ≤ s ∧ nilradical R ^ s = ⊥ := by
  obtain ⟨s, hs⟩ := IsNoetherianRing.isNilpotent_nilradical R
  exact ⟨s + 1, Nat.le_add_left 1 s, by rw [pow_succ, hs, zero_mul, Ideal.zero_eq_bot]⟩

/-- Every commutative finite `ℤ`-algebra has `nilradical R ^ s = ⊥` for some `s ≥ 1`. -/
theorem exists_nilradical_pow_eq_bot_of_finite_int [Module.Finite ℤ R] :
    ∃ s : ℕ, 1 ≤ s ∧ nilradical R ^ s = ⊥ := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite ℤ R
  exact exists_nilradical_pow_eq_bot

private lemma closure_units_mk_eq_top_of_ideal_eq {I J : Ideal R} (hIJ : I = J) {S : Set Rˣ}
    (hS : Subgroup.closure (Units.map (Ideal.Quotient.mk I).toMonoidHom '' S) = ⊤) :
    Subgroup.closure (Units.map (Ideal.Quotient.mk J).toMonoidHom '' S) = ⊤ := by
  subst hIJ; exact hS

private lemma units_map_mk_image_setOf_val (I : Ideal R) {S : Set R} (hS : ∀ x ∈ S, IsUnit x) :
    Units.map (Ideal.Quotient.mk I).toMonoidHom '' {u : Rˣ | (u : R) ∈ S} =
      {v : (R ⧸ I)ˣ | ∃ x ∈ S, Ideal.Quotient.mk I x = (v : R ⧸ I)} := by
  ext v
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨(u : R), hu, h ▸ rfl⟩,
    fun ⟨x, hx, hxv⟩ ↦ ⟨(hS x hx).unit, by simpa using hx, Units.ext (by simpa using hxv)⟩⟩

/-- Correctness of the nilradical-power filtration algorithm for computing generators of `Rˣ`:
if `nilradical R ^ s = ⊥` (`1 ≤ s`), `G₀` lifts generators of `(R ⧸ nilradical R)ˣ`, and each
`G_step i` (`2 ≤ i ≤ s`) lifts generators of the kernel of
`(R ⧸ nilradical R ^ i)ˣ →* (R ⧸ nilradical R ^ (i - 1))ˣ`, then their union generates `Rˣ`. -/
theorem unitGroup_generators_nilradical_filtration {s : ℕ}
    (hs1 : 1 ≤ s) (hs : nilradical R ^ s = ⊥)
    (G₀ : Set Rˣ)
    (hG₀ : Subgroup.closure
      (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom '' G₀) = ⊤)
    (G_step : ℕ → Set Rˣ)
    (hG_step : ∀ i : ℕ, 2 ≤ i → i ≤ s →
      (Units.map (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (by omega : i - 1 ≤ i) :
          nilradical R ^ i ≤ nilradical R ^ (i - 1))).toMonoidHom).ker ≤
        Subgroup.closure
          (Units.map (Ideal.Quotient.mk (nilradical R ^ i)).toMonoidHom '' G_step i)) :
    Subgroup.closure (G₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ s), G_step i) = ⊤ := by
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ s →
      Subgroup.closure (Units.map (Ideal.Quotient.mk (nilradical R ^ k)).toMonoidHom ''
        (G₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ k), G_step i)) = ⊤ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ m ih =>
      intro hms
      rcases eq_or_ne m 0 with rfl | hm0
      · have hempty : (⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ 1), G_step i) = ∅ := by
          ext u; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
          intro i hi; omega
        rw [hempty, Set.union_empty]
        exact closure_units_mk_eq_top_of_ideal_eq (pow_one (nilradical R)).symm hG₀
      · have ih_m := ih (Nat.one_le_iff_ne_zero.mpr hm0) (Nat.le_of_succ_le hms)
        set S_m : Set Rˣ := G₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ m), G_step i
        have hS_succ : G₀ ∪ (⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ m + 1), G_step i) =
            S_m ∪ G_step (m + 1) := by
          ext u; simp only [S_m, Set.mem_union, Set.mem_iUnion]
          refine ⟨?_, ?_⟩
          · rintro (hu | ⟨i, ⟨hi2, him⟩, hu⟩)
            · exact Or.inl (Or.inl hu)
            · rcases eq_or_lt_of_le him with rfl | hlt
              · exact Or.inr hu
              · exact Or.inl (Or.inr ⟨i, ⟨hi2, Nat.lt_succ_iff.mp hlt⟩, hu⟩)
          · rintro ((hu | ⟨i, ⟨hi2, him⟩, hu⟩) | hu)
            · exact Or.inl hu
            · exact Or.inr ⟨i, ⟨hi2, Nat.le_succ_of_le him⟩, hu⟩
            · exact Or.inr ⟨m + 1, ⟨by omega, le_rfl⟩, hu⟩
        rw [hS_succ, Set.image_union]
        set hle : nilradical R ^ (m + 1) ≤ nilradical R ^ m :=
          Ideal.pow_le_pow_right (Nat.le_succ m)
        refine subgroup_closure_of_quotient (Units.map (Ideal.Quotient.factor hle).toMonoidHom)
          _ _ ?_ (hG_step (m + 1) (by omega) hms)
        rw [← Set.image_comp]; exact ih_m
  have htop_bot := closure_units_mk_eq_top_of_ideal_eq hs (hind s hs1 le_rfl)
  rw [eq_top_iff]
  intro u _
  have hmap : Units.map (Ideal.Quotient.mk (⊥ : Ideal R)).toMonoidHom u ∈
      (Subgroup.closure (G₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ s), G_step i)).map
        (Units.map (Ideal.Quotient.mk (⊥ : Ideal R)).toMonoidHom) := by
    rw [MonoidHom.map_closure, htop_bot]; exact Subgroup.mem_top _
  rcases hmap with ⟨v, hv, hvu⟩
  have hveq : v = u := Units.ext (sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp
    (by simpa [Units.coe_map] using congrArg Units.val hvu))))
  exact hveq ▸ hv

/-- Ring-element version of the nilradical-power filtration theorem: elements of `R` whose residue
classes mod `nilradical R` are units generating `(R ⧸ nilradical R)ˣ` together with elements whose
residue classes mod `nilradical R ^ i` lie in and generate
`1 + nilradical R ^ (i - 1) / nilradical R ^ i` (`2 ≤ i ≤ s`) are automatically units in `R`, and
the resulting units generate `Rˣ`. -/
theorem unitGroup_generators_nilradical_filtration_of_ring_elems {s : ℕ}
    (hs1 : 1 ≤ s) (hs : nilradical R ^ s = ⊥)
    (S₀ : Set R)
    (hS₀_unit : ∀ x ∈ S₀, IsUnit (Ideal.Quotient.mk (nilradical R) x))
    (hS₀_gen : Subgroup.closure
      {u : (R ⧸ nilradical R)ˣ | ∃ x ∈ S₀, Ideal.Quotient.mk (nilradical R) x = (u : R ⧸ _)} = ⊤)
    (S_step : ℕ → Set R)
    (hS_step_mem : ∀ i : ℕ, 2 ≤ i → i ≤ s → ∀ x ∈ S_step i,
      Ideal.Quotient.mk (nilradical R ^ i) x - 1 ∈
        (nilradical R ^ (i - 1)).map (Ideal.Quotient.mk (nilradical R ^ i)))
    (hS_step_gen : ∀ i : ℕ, 2 ≤ i → i ≤ s →
      (Units.map (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (by omega : i - 1 ≤ i) :
          nilradical R ^ i ≤ nilradical R ^ (i - 1))).toMonoidHom).ker ≤
        Subgroup.closure
          {u : (R ⧸ nilradical R ^ i)ˣ |
            ∃ x ∈ S_step i, Ideal.Quotient.mk (nilradical R ^ i) x = (u : R ⧸ _)}) :
    (∀ x ∈ S₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ s), S_step i, IsUnit x) ∧
      Subgroup.closure
        {u : Rˣ | (u : R) ∈ S₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ s), S_step i} = ⊤ := by
  have h0 : ∀ x ∈ S₀, IsUnit x := fun x hx ↦
    isUnit_of_isUnit_quotient_mk_of_le_nilradical le_rfl (hS₀_unit x hx)
  have hstep : ∀ i : ℕ, 2 ≤ i → i ≤ s → ∀ x ∈ S_step i, IsUnit x := fun i hi2 his x hx ↦
    isUnit_of_quotient_mk_sub_one_mem (Ideal.pow_le_pow_right (by omega : i - 1 ≤ i))
      (Ideal.pow_le_self (by omega)) (hS_step_mem i hi2 his x hx)
  refine ⟨?_, ?_⟩
  · rintro x (hx | hx)
    · exact h0 x hx
    · simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨i, ⟨hi2, his⟩, hxi⟩
      exact hstep i hi2 his x hxi
  · have hunion : {u : Rˣ | (u : R) ∈ S₀ ∪ ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ s), S_step i} =
        {u : Rˣ | (u : R) ∈ S₀} ∪
          ⋃ (i : ℕ) (_ : 2 ≤ i ∧ i ≤ s), {u : Rˣ | (u : R) ∈ S_step i} := by ext u; simp
    rw [hunion]
    refine unitGroup_generators_nilradical_filtration hs1 hs _ ?_ _ ?_
    · rw [units_map_mk_image_setOf_val _ h0]; exact hS₀_gen
    · intro i hi2 his; rw [units_map_mk_image_setOf_val _ (hstep i hi2 his)]
      exact hS_step_gen i hi2 his

end NilradicalFiltration

/-! ### Macaulay-basis generators of $1 + \mathrm{Rad}(0)$ -/

section MacaulayGenerators

private lemma ideal_pow_eq_span_fin_prods {R : Type*} [CommRing R] (F : Set R) (r : ℕ) :
    Ideal.span F ^ r =
      Ideal.span {y : R | ∃ a : Fin r → R, (∀ j, a j ∈ F) ∧ y = ∏ j : Fin r, a j} := by
  induction r with
  | zero =>
    have hset : {y : R | ∃ a : Fin 0 → R, (∀ j, a j ∈ F) ∧ y = ∏ j : Fin 0, a j} = {1} := by
      ext y; simp only [Set.mem_singleton_iff, Finset.univ_eq_empty, Finset.prod_empty]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, fun j ↦ j.elim0, h⟩⟩
    rw [pow_zero, hset, Ideal.span_singleton_one, Ideal.one_eq_top]
  | succ r ih =>
    rw [pow_succ, ih, Ideal.span_mul_span]; congr 1; ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
      exact ⟨Fin.snoc a v, fun j ↦ Fin.lastCases (by simpa using hv) (fun i ↦ by simpa using ha i)
        j, by rw [Fin.prod_univ_castSucc]; simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨∏ j : Fin r, a j.castSucc, ⟨fun j ↦ a j.castSucc, fun j ↦ ha j.castSucc, rfl⟩,
        a (Fin.last r), ha (Fin.last r), (Fin.prod_univ_castSucc a).symm⟩

private lemma span_int_mul_eq_ideal_span {R : Type*} [CommRing R] {𝒢 S : Set R}
    (h𝒢 : Submodule.span ℤ 𝒢 = ⊤) :
    Submodule.span ℤ {x : R | ∃ g ∈ 𝒢, ∃ y ∈ S, x = g * y} = (Ideal.span S).restrictScalars ℤ := by
  set M : Submodule ℤ R := Submodule.span ℤ {x : R | ∃ g ∈ 𝒢, ∃ y ∈ S, x = g * y}
  have hmul_gen : ∀ (r : R), ∀ y ∈ S, r * y ∈ M := fun r y hy ↦ by
    have hr : r ∈ Submodule.span ℤ 𝒢 := by rw [h𝒢]; exact Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨g, hg, y, hy, rfl⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [zsmul_eq_mul, mul_assoc, ← zsmul_eq_mul]; exact Submodule.smul_mem _ c ih
  have hmul_M : ∀ (r : R), ∀ z ∈ M, r * z ∈ M := fun r z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨g, _, y, hy, rfl⟩; rw [← mul_assoc]; exact hmul_gen (r * g) y hy
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  refine le_antisymm
    (Submodule.span_le.mpr fun _ ⟨g, _, _, hy, h⟩ ↦
      h ▸ Ideal.mul_mem_left _ g (Ideal.subset_span hy))
    fun z hz ↦ ?_
  change z ∈ Ideal.span S at hz
  induction hz using Submodule.span_induction with
  | mem y hy => simpa using hmul_gen 1 y hy
  | zero => exact M.zero_mem
  | add _ _ _ _ ih₁ ih₂ => exact M.add_mem ih₁ ih₂
  | smul r _ _ ih => exact hmul_M r _ ih

/-- For a commutative ring `R`, a `ℤ`-module generating set `𝒢`, an ideal generating set `F`, and
a nilpotency bound `s`, the set of units `1 + g * ∏ j : Fin r, a j` (`1 ≤ r < s`, `g ∈ 𝒢`,
`a j ∈ F`). -/
def oneAddPowerGenerators {R : Type*} [CommRing R] (𝒢 F : Set R) (s : ℕ) : Set Rˣ :=
  {u | ∃ r : ℕ, 1 ≤ r ∧ r < s ∧ ∃ g ∈ 𝒢, ∃ a : Fin r → R,
    (∀ j, a j ∈ F) ∧ (u : R) = 1 + g * ∏ j : Fin r, a j}

@[simp]
theorem mem_oneAddPowerGenerators_iff {R : Type*} [CommRing R] (𝒢 F : Set R) (s : ℕ) (u : Rˣ) :
    u ∈ oneAddPowerGenerators 𝒢 F s ↔
      ∃ r : ℕ, 1 ≤ r ∧ r < s ∧ ∃ g ∈ 𝒢, ∃ a : Fin r → R,
        (∀ j, a j ∈ F) ∧ (u : R) = 1 + g * ∏ j : Fin r, a j :=
  Iff.rfl

/-- General-ring generating theorem for `1 + nilradical R`: if `nilradical R ^ s = ⊥` (`1 ≤ s`),
`𝒢` generates `R` as a `ℤ`-module, and `F` generates `nilradical R` as an ideal, then
`oneAddPowerGenerators 𝒢 F s` generates `oneAddIdealSubgroup (nilradical R) le_rfl`. -/
theorem one_add_nilradical_generated_by_additive_gens_and_ideal_gens {R : Type*} [CommRing R]
    {s : ℕ} (hs1 : 1 ≤ s) (hs : nilradical R ^ s = ⊥)
    {𝒢 F : Set R} (h𝒢 : Submodule.span ℤ 𝒢 = ⊤) (hF : Ideal.span F = nilradical R) :
    Subgroup.closure (oneAddPowerGenerators 𝒢 F s) =
      oneAddIdealSubgroup (nilradical R) le_rfl := by
  set H : Subgroup Rˣ := Subgroup.closure (oneAddPowerGenerators 𝒢 F s)
  let P : ℕ → Set R := fun r ↦
    {x : R | ∃ g ∈ 𝒢, ∃ a : Fin r → R, (∀ j, a j ∈ F) ∧ x = g * ∏ j : Fin r, a j}
  have hP_span :
      ∀ r : ℕ, Submodule.span ℤ (P r) = (nilradical R ^ r).restrictScalars ℤ := fun r ↦ by
    have hP_eq : P r = {x : R | ∃ g ∈ 𝒢, ∃ y ∈
        {y : R | ∃ a : Fin r → R, (∀ j, a j ∈ F) ∧ y = ∏ j : Fin r, a j}, x = g * y} := by
      ext x
      exact ⟨fun ⟨g, hg, a, ha, h⟩ ↦ ⟨g, hg, _, ⟨a, ha, rfl⟩, h⟩,
        fun ⟨g, hg, _, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨g, hg, a, ha, h⟩⟩
    rw [hP_eq, span_int_mul_eq_ideal_span h𝒢, ← ideal_pow_eq_span_fin_prods F r, hF]
  have hP_sub : ∀ r : ℕ, P r ⊆ ((nilradical R ^ r : Ideal R) : Set R) := fun r x hx ↦ by
    have hx' : x ∈ Submodule.span ℤ (P r) := Submodule.subset_span hx
    rw [hP_span r] at hx'; exact hx'
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rw [Subgroup.closure_le]
    rintro u ⟨r, hr1, _, g, hg, a, ha, hu⟩
    rw [SetLike.mem_coe, mem_oneAddIdealSubgroup_iff, hu, add_sub_cancel_left]
    exact Ideal.pow_le_self (by omega) (hP_sub r ⟨g, hg, a, ha, rfl⟩)
  · have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ s →
        ∃ v ∈ H, ((v⁻¹ * u : Rˣ) : R) - 1 ∈ nilradical R ^ k := by
      intro k hk1
      induction k with
      | zero => omega
      | succ m ih =>
        intro hms
        rcases eq_or_ne m 0 with rfl | hm0
        · exact ⟨1, H.one_mem, by
            simpa [pow_one] using (mem_oneAddIdealSubgroup_iff (nilradical R) le_rfl u).mp hu⟩
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          rcases ih hm1 (Nat.le_of_succ_le hms) with ⟨v, hvH, hvw⟩
          set w : Rˣ := v⁻¹ * u
          set mk : R →+* R ⧸ nilradical R ^ (m + 1) := Ideal.Quotient.mk (nilradical R ^ (m + 1))
          set Jbar : Ideal (R ⧸ nilradical R ^ (m + 1)) := (nilradical R ^ m).map mk
          have hJbar_sq : Jbar ^ 2 = ⊥ := by
            rw [← Ideal.map_pow, ← pow_mul, eq_bot_iff]
            refine le_trans (Ideal.map_mono (Ideal.pow_le_pow_right (by omega : m + 1 ≤ m * 2))) ?_
            rw [Ideal.map_le_iff_le_comap]
            exact fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx
          have hT_sub : mk '' P m ⊆ (Jbar : Set (R ⧸ nilradical R ^ (m + 1))) :=
            fun _ ⟨_, hx, h⟩ ↦ h ▸ Ideal.mem_map_of_mem mk (hP_sub m hx)
          have hT_span : Submodule.span ℤ (mk '' P m) = Jbar.restrictScalars ℤ := by
            refine le_antisymm (Submodule.span_le.mpr hT_sub) fun _ hy ↦ ?_
            rcases Ideal.mem_image_of_mem_map_of_surjective mk Ideal.Quotient.mk_surjective hy
              with ⟨x, hx, rfl⟩
            have hmap : mk.toIntLinearMap x ∈ (Submodule.span ℤ (P m)).map mk.toIntLinearMap :=
              Submodule.mem_map_of_mem (by rw [hP_span m]; exact hx)
            rwa [Submodule.map_span] at hmap
          have hw_mem : Units.map mk.toMonoidHom w ∈
              oneAddIdealSubgroup Jbar (le_nilradical_of_pow_eq_bot hJbar_sq) := by
            rw [mem_oneAddIdealSubgroup_iff]
            simpa [Units.coe_map, map_sub, map_one] using Ideal.mem_map_of_mem mk hvw
          rw [← oneAddIdealSubgroup_eq_closure_of_sq_eq_bot hJbar_sq hT_sub hT_span] at hw_mem
          set U_m : Set Rˣ := {z : Rˣ | ∃ x ∈ P m, (z : R) = 1 + x}
          have hU_img :
              {u' : (R ⧸ nilradical R ^ (m + 1))ˣ | ∃ y ∈ mk '' P m, (u' : R ⧸ _) = 1 + y} =
                Units.map mk.toMonoidHom '' U_m := by
            ext u'
            refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hu'⟩ ↦ ?_, fun ⟨_, ⟨x, hx, hzx⟩, h⟩ ↦
              ⟨mk x, ⟨x, hx, rfl⟩, by simp [← h, hzx, map_add, map_one]⟩⟩
            have hx_nil : IsNilpotent x :=
              mem_nilradical.mp (Ideal.pow_le_self (by omega) (hP_sub m hx))
            exact ⟨oneAddNilpotentUnit x hx_nil, ⟨x, hx, oneAddNilpotentUnit_coe x hx_nil⟩,
              Units.ext (by simpa [map_add, map_one] using hu'.symm)⟩
          rw [hU_img, ← MonoidHom.map_closure] at hw_mem
          rcases hw_mem with ⟨v', hv'_cl, hv'_eq⟩
          have hv'_H : v' ∈ H := by
            refine Subgroup.closure_mono ?_ hv'_cl
            intro z hz
            rcases hz with ⟨_, ⟨g, hg, a, ha, rfl⟩, hzv⟩
            exact ⟨m, hm1, by omega, g, hg, a, ha, hzv⟩
          refine ⟨v * v', H.mul_mem hvH hv'_H, ?_⟩
          have hker : v'⁻¹ * w ∈ (Units.map mk.toMonoidHom).ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hv'_eq, inv_mul_cancel]
          rw [units_quotient_le_nilradical_ker (nilradical R ^ (m + 1))
            (Ideal.pow_le_self (by omega)), mem_oneAddIdealSubgroup_iff] at hker
          simpa [w, mul_assoc] using hker
    rcases hstep s hs1 le_rfl with ⟨v, hvH, hvu⟩
    rw [hs, Ideal.mem_bot, sub_eq_zero] at hvu
    have hveq : v⁻¹ * u = 1 := Units.ext hvu
    exact (by rw [← mul_one v, ← hveq, mul_inv_cancel_left] : u = v) ▸ hvH

section MacaulayBasis

variable {n k : ℕ} (σ : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℤ))
  (f : Fin k → MvPolynomial (Fin n) ℤ)

/-- The set of units `1 + t̄ * f̄_i` (`t ∈ macaulayOrderIdeal σ I`, `i : Fin k`). -/
def macaulayNilradicalGenerators : Set (MvPolynomial (Fin n) ℤ ⧸ I)ˣ :=
  {u | ∃ t ∈ macaulayOrderIdeal σ I, ∃ i : Fin k,
    (u : MvPolynomial (Fin n) ℤ ⧸ I) = 1 + Ideal.Quotient.mk I (monomial t (1 : ℤ) * f i)}

@[simp]
theorem mem_macaulayNilradicalGenerators_iff (u : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    u ∈ macaulayNilradicalGenerators σ I f ↔
      ∃ t ∈ macaulayOrderIdeal σ I, ∃ i : Fin k,
        (u : MvPolynomial (Fin n) ℤ ⧸ I) =
          1 + Ideal.Quotient.mk I (monomial t (1 : ℤ) * f i) :=
  Iff.rfl

/-- The set of units `1 + t̄ * ∏ j, f̄_{idx j}` (`1 ≤ r < s`, `t ∈ macaulayOrderIdeal σ I`,
`idx : Fin r → Fin k`). -/
def macaulayNilradicalPowerGenerators (s : ℕ) : Set (MvPolynomial (Fin n) ℤ ⧸ I)ˣ :=
  {u | ∃ r : ℕ, 1 ≤ r ∧ r < s ∧ ∃ t ∈ macaulayOrderIdeal σ I, ∃ idx : Fin r → Fin k,
    (u : MvPolynomial (Fin n) ℤ ⧸ I) =
      1 + Ideal.Quotient.mk I (monomial t (1 : ℤ) * ∏ j : Fin r, f (idx j))}

@[simp]
theorem mem_macaulayNilradicalPowerGenerators_iff (s : ℕ) (u : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    u ∈ macaulayNilradicalPowerGenerators σ I f s ↔
      ∃ r : ℕ, 1 ≤ r ∧ r < s ∧ ∃ t ∈ macaulayOrderIdeal σ I, ∃ idx : Fin r → Fin k,
        (u : MvPolynomial (Fin n) ℤ ⧸ I) =
          1 + Ideal.Quotient.mk I (monomial t (1 : ℤ) * ∏ j : Fin r, f (idx j)) :=
  Iff.rfl

/-- At `s = 2`, `macaulayNilradicalPowerGenerators` equals `macaulayNilradicalGenerators`. -/
theorem macaulayNilradicalPowerGenerators_two :
    macaulayNilradicalPowerGenerators σ I f 2 = macaulayNilradicalGenerators σ I f := by
  ext u
  simp only [mem_macaulayNilradicalPowerGenerators_iff, mem_macaulayNilradicalGenerators_iff]
  refine ⟨fun ⟨r, hr1, hr2, t, ht, idx, hu⟩ ↦ ?_,
    fun ⟨t, ht, i, hu⟩ ↦ ⟨1, le_rfl, by omega, t, ht, fun _ ↦ i, by simpa using hu⟩⟩
  have hr : r = 1 := by omega
  subst hr; exact ⟨t, ht, idx 0, by simpa using hu⟩

/-- Every product `t̄ * ∏ j, f̄_{idx j}` (`1 ≤ r < s`) is nilpotent when the residue classes of `f`
generate `nilradical`, and `1 + ...` belongs to `macaulayNilradicalPowerGenerators`. -/
theorem oneAddNilpotentUnit_mem_macaulayNilradicalPowerGenerators
    (hf : Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk I (f i))) =
      nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
    {s r : ℕ} (hr1 : 1 ≤ r) (hrs : r < s)
    {t : Fin n →₀ ℕ} (ht : t ∈ macaulayOrderIdeal σ I) (idx : Fin r → Fin k) :
    ∃ hnil : IsNilpotent (Ideal.Quotient.mk I (monomial t (1 : ℤ) * ∏ j : Fin r, f (idx j))),
      oneAddNilpotentUnit _ hnil ∈ macaulayNilradicalPowerGenerators σ I f s := by
  have hnil : IsNilpotent (Ideal.Quotient.mk I (monomial t (1 : ℤ) * ∏ j : Fin r, f (idx j))) := by
    rw [← mem_nilradical, map_mul, map_prod]
    have hprod : (∏ j : Fin r, Ideal.Quotient.mk I (f (idx j))) ∈
        nilradical (MvPolynomial (Fin n) ℤ ⧸ I) ^ r := by
      simpa using Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin r)))
        (I := fun _ ↦ nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
        (fun j _ ↦ hf ▸ Ideal.subset_span ⟨idx j, rfl⟩)
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_self (by omega) hprod)
  exact ⟨hnil, r, hr1, hrs, t, ht, idx, oneAddNilpotentUnit_coe _ hnil⟩

/-- Every `t̄ * f̄_i` is nilpotent and `1 + t̄ * f̄_i` lies in `macaulayNilradicalGenerators`. -/
theorem oneAddNilpotentUnit_mem_macaulayNilradicalGenerators
    (hf : Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk I (f i))) =
      nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
    {t : Fin n →₀ ℕ} (ht : t ∈ macaulayOrderIdeal σ I) (i : Fin k) :
    ∃ hnil : IsNilpotent (Ideal.Quotient.mk I (monomial t (1 : ℤ) * f i)),
      oneAddNilpotentUnit _ hnil ∈ macaulayNilradicalGenerators σ I f := by
  rcases oneAddNilpotentUnit_mem_macaulayNilradicalPowerGenerators σ I f hf
    (s := 2) (r := 1) le_rfl (by omega) ht (fun _ ↦ i) with ⟨hnil, hmem⟩
  rw [macaulayNilradicalPowerGenerators_two] at hmem
  exact ⟨by simpa using hnil, by simpa using hmem⟩

/-- Repaired Macaulay-basis generating theorem for `1 + nilradical R` with arbitrary nilpotency
index `s ≥ 1`: if `nilradical R ^ s = ⊥` and the residue classes of `f` generate `nilradical R`,
then `macaulayNilradicalPowerGenerators σ I f s` generates
`oneAddIdealSubgroup (nilradical R) le_rfl`. -/
theorem one_add_nilradical_generated_by_macaulay_powers
    (hf : Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk I (f i))) =
      nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : nilradical (MvPolynomial (Fin n) ℤ ⧸ I) ^ s = ⊥) :
    Subgroup.closure (macaulayNilradicalPowerGenerators σ I f s) =
      oneAddIdealSubgroup (nilradical (MvPolynomial (Fin n) ℤ ⧸ I)) le_rfl := by
  set 𝒢 : Set (MvPolynomial (Fin n) ℤ ⧸ I) :=
    (fun t ↦ Ideal.Quotient.mk I (monomial t (1 : ℤ))) '' macaulayOrderIdeal σ I
  set F : Set (MvPolynomial (Fin n) ℤ ⧸ I) := Set.range (fun i : Fin k ↦ Ideal.Quotient.mk I (f i))
  have heq : macaulayNilradicalPowerGenerators σ I f s = oneAddPowerGenerators 𝒢 F s := by
    ext u
    simp only [mem_macaulayNilradicalPowerGenerators_iff, mem_oneAddPowerGenerators_iff]
    refine ⟨fun ⟨r, hr1, hrs, t, ht, idx, hu⟩ ↦
      ⟨r, hr1, hrs, Ideal.Quotient.mk I (monomial t (1 : ℤ)), ⟨t, ht, rfl⟩,
        fun j ↦ Ideal.Quotient.mk I (f (idx j)), fun j ↦ ⟨idx j, rfl⟩,
        by simpa [map_mul, map_prod] using hu⟩, ?_⟩
    rintro ⟨r, hr1, hrs, _, ⟨t, ht, rfl⟩, a, ha, hu⟩
    choose idx hidx using (ha : ∀ j : Fin r, ∃ i : Fin k, Ideal.Quotient.mk I (f i) = a j)
    exact ⟨r, hr1, hrs, t, ht, idx, by simpa [map_mul, map_prod, hidx] using hu⟩
  rw [heq]
  exact one_add_nilradical_generated_by_additive_gens_and_ideal_gens hs1 hs
    (macaulay_basis_theorem σ I) hf

/-- Square-zero Macaulay-basis generating theorem for `1 + nilradical R`: if
`nilradical R ^ 2 = ⊥` and the residue classes of `f` generate `nilradical R`, then
`macaulayNilradicalGenerators σ I f` generates `oneAddIdealSubgroup (nilradical R) le_rfl`. -/
theorem one_add_nilradical_generated_of_sq_eq_bot
    (hf : Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk I (f i))) =
      nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
    (hsq : nilradical (MvPolynomial (Fin n) ℤ ⧸ I) ^ 2 = ⊥) :
    Subgroup.closure (macaulayNilradicalGenerators σ I f) =
      oneAddIdealSubgroup (nilradical (MvPolynomial (Fin n) ℤ ⧸ I)) le_rfl := by
  rw [← macaulayNilradicalPowerGenerators_two]
  exact one_add_nilradical_generated_by_macaulay_powers σ I f hf (by omega) hsq

/-- For a finite `ℤ`-algebra `ℤ[x_1, ..., x_n] / I`, `macaulayNilradicalPowerGenerators` is
finite. -/
theorem macaulayNilradicalPowerGenerators_finite
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] (s : ℕ) :
    (macaulayNilradicalPowerGenerators σ I f s).Finite := by
  set U : Set (MvPolynomial (Fin n) ℤ ⧸ I) :=
    ⋃ r ∈ (Finset.Ico 1 s : Set ℕ),
      (fun p : (Fin n →₀ ℕ) × (Fin r → Fin k) ↦
        1 + Ideal.Quotient.mk I (monomial p.1 (1 : ℤ) * ∏ j : Fin r, f (p.2 j))) ''
        (macaulayOrderIdeal σ I ×ˢ (Set.univ : Set (Fin r → Fin k)))
  have hU_fin : U.Finite := (Finset.finite_toSet (Finset.Ico 1 s)).biUnion fun _ _ ↦
    ((macaulayOrderIdeal_finite σ I).prod Set.finite_univ).image _
  refine (hU_fin.preimage Units.val_injective.injOn).subset fun u ⟨r, hr1, hrs, t, ht, idx, hu⟩ ↦ ?_
  simp only [U, Set.mem_preimage, Set.mem_iUnion, Finset.mem_coe, Finset.mem_Ico]
  exact ⟨r, ⟨hr1, hrs⟩, (t, idx), ⟨ht, Set.mem_univ _⟩, hu.symm⟩

/-- For a finite `ℤ`-algebra `ℤ[x_1, ..., x_n] / I`, `macaulayNilradicalGenerators` is finite. -/
theorem macaulayNilradicalGenerators_finite
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] :
    (macaulayNilradicalGenerators σ I f).Finite := by
  rw [← macaulayNilradicalPowerGenerators_two]
  exact macaulayNilradicalPowerGenerators_finite σ I f 2

/-- Combining lifts `G₀` of generators of `(R ⧸ nilradical R)ˣ` with
`macaulayNilradicalPowerGenerators σ I f s` generates `Rˣ`. -/
theorem unitGroup_generated_by_reduced_and_macaulay_powers
    (hf : Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk I (f i))) =
      nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : nilradical (MvPolynomial (Fin n) ℤ ⧸ I) ^ s = ⊥)
    (G₀ : Set (MvPolynomial (Fin n) ℤ ⧸ I)ˣ)
    (hG₀ : Subgroup.closure (Units.map (Ideal.Quotient.mk
      (nilradical (MvPolynomial (Fin n) ℤ ⧸ I))).toMonoidHom '' G₀) = ⊤) :
    Subgroup.closure (G₀ ∪ macaulayNilradicalPowerGenerators σ I f s) = ⊤ := by
  refine subgroup_closure_of_quotient (Units.map (Ideal.Quotient.mk
    (nilradical (MvPolynomial (Fin n) ℤ ⧸ I))).toMonoidHom) G₀ _ hG₀ ?_
  rw [units_quotient_nilradical_ker,
    one_add_nilradical_generated_by_macaulay_powers σ I f hf hs1 hs]

/-- Square-zero specialization: lifts `G₀` of generators of `(R ⧸ nilradical R)ˣ` together with
`macaulayNilradicalGenerators σ I f` generate `Rˣ`. -/
theorem unitGroup_generated_by_reduced_and_macaulay_of_sq_eq_bot
    (hf : Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk I (f i))) =
      nilradical (MvPolynomial (Fin n) ℤ ⧸ I))
    (hsq : nilradical (MvPolynomial (Fin n) ℤ ⧸ I) ^ 2 = ⊥)
    (G₀ : Set (MvPolynomial (Fin n) ℤ ⧸ I)ˣ)
    (hG₀ : Subgroup.closure (Units.map (Ideal.Quotient.mk
      (nilradical (MvPolynomial (Fin n) ℤ ⧸ I))).toMonoidHom '' G₀) = ⊤) :
    Subgroup.closure (G₀ ∪ macaulayNilradicalGenerators σ I f) = ⊤ := by
  rw [← macaulayNilradicalPowerGenerators_two]
  exact unitGroup_generated_by_reduced_and_macaulay_powers σ I f hf (by omega) hsq G₀ hG₀

end MacaulayBasis

end MacaulayGenerators

end Papers.arxiv_2405_07002
