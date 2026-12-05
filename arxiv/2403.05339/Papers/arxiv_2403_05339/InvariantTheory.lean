module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu, "Manin triples and bialgebras of
   Left-Alia algebras associated to invariant theory", arXiv:2403.05339 (v1),
   https://arxiv.org/abs/2403.05339. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.LeftAlia.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.FiniteType
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.FixedSubmodule
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RepresentationTheory.SymmetricAlgebra.FiniteType

/-!
# Pseudo-Reflections and Twisted Deviations in Invariant Theory (`arXiv:2403.05339v1`)

This module formalizes Section 2 ("Pseudo-Reflections and Twisted Deviations in Invariant Theory"),
Theorem A(b) and its Chevalley-theorem corollary, and Example 3.5 of Chuangchuang Kang, Guilai Liu,
Zhuo Wang, and Shizhuo Yu, *Manin triples and bialgebras of Left-Alia algebras associated to
invariant theory* (`arXiv:2403.05339v1`, `main.tex`).

The coordinate ring `S = K[V]` is represented canonically by `SymmetricAlgebra K (Module.Dual K V)`
with the contragredient `G`-action `ρ.dual.symmetricAlgebra` and invariant subalgebra
`ρ.dual.symmetricAlgebraInvariants`. Example 3.5 is formalized on `MvPolynomial (Fin 3) K` and
connected directly via `SymmetricAlgebra.equivMvPolynomial` to the coordinate-free theory.

## Main declarations

- **Section 2.1 (`Preliminary on Invariant Theory`)**:
  `Papers.arxiv_2403_05339.symmetricAlgebra_dual_monomial`,
  `Papers.arxiv_2403_05339.finiteType_invariants`,
  `Papers.arxiv_2403_05339.moduleFinite_over_invariants`,
  `Papers.arxiv_2403_05339.hilbert_noether_invariants_finiteness`,
  `Papers.arxiv_2403_05339.IsPseudoReflection`,
  `Papers.arxiv_2403_05339.quotFixedSubmoduleEquivRangeIdSub`,
  `Papers.arxiv_2403_05339.finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule`,
  `Papers.arxiv_2403_05339.isPseudoReflection_representation_iff`,
  `Papers.arxiv_2403_05339.pseudoreflectionSubgroup_eq_closure_isPseudoReflection`,
  `Papers.arxiv_2403_05339.chevalley_shephard_todd`,
  `Papers.arxiv_2403_05339.dualAut`,
  `Papers.arxiv_2403_05339.IsPseudoReflection.dualAut`.
- **Section 2.2 (`Pseudo-Reflections Induced by Twisted Deviations`) & Theorem A**:
  `Papers.arxiv_2403_05339.isTwistedDerivation_id_iff_exists_derivation`,
  `Papers.arxiv_2403_05339.exists_dual_decomp_of_isPseudoReflection`,
  `Papers.arxiv_2403_05339.exists_eval_decomp_of_isPseudoReflection`,
  `Papers.arxiv_2403_05339.evalDecompVec`,
  `Papers.arxiv_2403_05339.coordRingAut`,
  `Papers.arxiv_2403_05339.pseudoReflectionTwistedDeriv`,
  `Papers.arxiv_2403_05339.isTwistedDerivation_pseudoReflectionTwistedDeriv`,
  `Papers.arxiv_2403_05339.existsUnique_twistedDeriv_of_isPseudoReflection`,
  `Papers.arxiv_2403_05339.pseudoReflectionTwistedDeriv_ι`,
  `Papers.arxiv_2403_05339.id_sub_eval_smulRight_eq_dualAut`,
  `Papers.arxiv_2403_05339.isPseudoReflection_id_sub_eval_smulRight`,
  `Papers.arxiv_2403_05339.not_mapsTo_range_ι_id_sub_pseudoReflectionTwistedDeriv`,
  `Papers.arxiv_2403_05339.pow_id_sub_pseudoReflectionTwistedDeriv_ne_one`,
  `Papers.arxiv_2403_05339.remark28_counterexample`,
  `Papers.arxiv_2403_05339.isLeftAlia_pseudoReflectionBracket`,
  `Papers.arxiv_2403_05339.chevalley_generators_induce_leftAlia`.
- **Example 3.5 (`K[x₁, x₂, x₃]` reflection)**:
  `Papers.arxiv_2403_05339.swapReflection3`,
  `Papers.arxiv_2403_05339.swapReflectionPoly`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_X_zero`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_X_one`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_X_two`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_X_zero_pow`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_X_one_pow`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_X_two_pow`,
  `Papers.arxiv_2403_05339.swapTwistedDeriv_monomial`,
  `Papers.arxiv_2403_05339.twistedBracket_swapReflectionPoly_monomial`,
  `Papers.arxiv_2403_05339.isLeftAlia_swapBracket`.

## Source correspondence

- Section 2.1, Eq. `\ref{eq:action}` (ll. 338–341): `symmetricAlgebra_dual_monomial`.
- Section 2.1, Hilbert–Noether Theorem (ll. 345–352): `finiteType_invariants`,
  `moduleFinite_over_invariants`, `hilbert_noether_invariants_finiteness`.
- Section 2.1, Pseudo-reflection definition (ll. 354–356): `IsPseudoReflection`,
  `quotFixedSubmoduleEquivRangeIdSub`, `isPseudoReflection_representation_iff`.
- Section 2.1, Chevalley–Shephard–Todd Theorem (ll. 358–360):
  `pseudoreflectionSubgroup_eq_closure_isPseudoReflection`, `chevalley_shephard_todd`.
- Section 2.1, `\label{dual}` (ll. 363–380): `dualAut`, `IsPseudoReflection.dualAut`.
- Section 2.2, Remark on ordinary derivations (ll. 390–392):
  `isTwistedDerivation_id_iff_exists_derivation`.
- Section 2.2, Rank-one decompositions & `\label{eq:ref}` (ll. 394–408):
  `exists_dual_decomp_of_isPseudoReflection`, `exists_eval_decomp_of_isPseudoReflection`,
  `evalDecompVec`, `coordRingAut`.
- Section 2.2, `\label{main12}` (ll. 410–443): `pseudoReflectionTwistedDeriv`,
  `existsUnique_twistedDeriv_of_isPseudoReflection`.
- Section 2.2, Remark on restriction to `V*` (ll. 444–446): `pseudoReflectionTwistedDeriv_ι`,
  `id_sub_eval_smulRight_eq_dualAut`, `isPseudoReflection_id_sub_eval_smulRight`,
  `not_mapsTo_range_ι_id_sub_pseudoReflectionTwistedDeriv`,
  `pow_id_sub_pseudoReflectionTwistedDeriv_ne_one`, `remark28_counterexample`.
- Section 1.2, Theorem A(b) & Chevalley corollary (ll. 272–278):
  `isLeftAlia_pseudoReflectionBracket`, `chevalley_generators_induce_leftAlia`.
- Section 3.2, Example 3.5 (ll. 530–558): `swapReflection3`, `swapReflectionPoly`,
  `swapTwistedDeriv`, `swapTwistedDeriv_X_*`, `swapTwistedDeriv_monomial`,
  `twistedBracket_swapReflectionPoly_monomial`, `isLeftAlia_swapBracket`.

## Formalization Notes

1. **Remark after Theorem `\ref{main12}` (ll. 444–446 of `arXiv:2403.05339v1`)**: The first
   claim (`D_R = Δ_R` on `V*`) holds as `pseudoReflectionTwistedDeriv_ι`. The second claim states
   that restricting `I - D_R` to `V*` yields a pseudo-reflection on `V*`. However, `D_R` maps
   `ι(V*)` into scalars `algebraMap K S`, omitting the factor `l_R`; in characteristic zero,
   `I - D_R` neither preserves `ι(V*)` (`not_mapsTo_range_ι_id_sub_pseudoReflectionTwistedDeriv`)
   nor has finite order (`pow_id_sub_pseudoReflectionTwistedDeriv_ne_one`, instantiated on all
   standing assumptions in `remark28_counterexample`). The repaired statement replaces `I - D_R`
   by `x ↦ x - (x Δ_R) • l_R = dualAut R` (`isPseudoReflection_id_sub_eval_smulRight`).
2. **Theorem `\ref{main12}` (l. 411)**: States `"For each f ∈ S, there exists a twisted
   derivation D_R : S → S"`, whereas the proof constructs a single global `D_R` independent of `f`
   (`existsUnique_twistedDeriv_of_isPseudoReflection`); line 442 also writes `R(fh)` in place of
   `D_R(fh)`.
3. **Example 3.5 (ll. 535, 543)**: Line 535 prints `-x_1^{n_2-1} x_2` instead of `-x_1^{n_2-2} x_2`
   and line 543 prints `-x_1^{n_1} x_2^{n_2-1}` instead of `-x_1^{n_{i,1}} x_2^{n_{i,2}-1}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_05339

open PaperLib.LeftAlia TauCeti.SymmetricAlgebra

/-! ### Section 2.1: Preliminary on Invariant Theory -/

section Preliminary

/-- The induced action of `g : G` on the coordinate ring `SymmetricAlgebra K (Module.Dual K V)`
acts multiplicatively on monomials of linear forms. -/
theorem symmetricAlgebra_dual_monomial {K G V : Type*} [CommSemiring K] [Group G]
    [AddCommMonoid V] [Module K V] (ρ : Representation K G V) (g : G) {n : ℕ}
    (x : Fin n → Module.Dual K V) (e : Fin n → ℕ) :
    ρ.dual.symmetricAlgebra g (∏ i, SymmetricAlgebra.ι K (Module.Dual K V) (x i) ^ e i) =
      ∏ i, SymmetricAlgebra.ι K (Module.Dual K V) (ρ.dual g (x i)) ^ e i := by
  simp only [Representation.symmetricAlgebra_apply, map_prod, map_pow, SymmetricAlgebra.map_apply_ι]

section Finiteness

variable {K G V : Type*} [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V)

/-- Hilbert–Noether finiteness, part (a): the invariant subalgebra
`ρ.dual.symmetricAlgebraInvariants` is a finitely generated `K`-algebra. -/
theorem finiteType_invariants : Algebra.FiniteType K ρ.dual.symmetricAlgebraInvariants :=
  inferInstance

/-- Hilbert–Noether finiteness, part (b): the coordinate ring
`SymmetricAlgebra K (Module.Dual K V)` is a finitely generated module over the invariants. -/
theorem moduleFinite_over_invariants :
    Module.Finite ρ.dual.symmetricAlgebraInvariants (SymmetricAlgebra K (Module.Dual K V)) :=
  inferInstance

/-- Hilbert–Noether finiteness theorem for polynomial invariants of a finite linear group:
`S^G` is a finitely generated `K`-algebra and `S` is a finitely generated `S^G`-module. -/
theorem hilbert_noether_invariants_finiteness :
    Algebra.FiniteType K ρ.dual.symmetricAlgebraInvariants ∧
      Module.Finite ρ.dual.symmetricAlgebraInvariants (SymmetricAlgebra K (Module.Dual K V)) :=
  ⟨finiteType_invariants ρ, moduleFinite_over_invariants ρ⟩

end Finiteness

section PseudoReflectionDef

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear automorphism `R : V ≃ₗ[K] V` is a *pseudo-reflection* if it has finite order
(`∃ m > 0, R ^ m = 1`) and `LinearMap.range (LinearMap.id - R.toLinearMap)` is
one-dimensional. -/
def IsPseudoReflection (R : V ≃ₗ[K] V) : Prop :=
  (∃ m : ℕ, 0 < m ∧ R ^ m = 1) ∧
    Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) = 1

/-- Definitional unfolding of `IsPseudoReflection`. -/
theorem isPseudoReflection_def (R : V ≃ₗ[K] V) :
    IsPseudoReflection R ↔
      (∃ m : ℕ, 0 < m ∧ R ^ m = 1) ∧
        Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) = 1 :=
  Iff.rfl

@[simp, grind =] theorem isPseudoReflection_iff (R : V ≃ₗ[K] V) :
    IsPseudoReflection R ↔
      (∃ m : ℕ, 0 < m ∧ R ^ m = 1) ∧
        Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) = 1 :=
  Iff.rfl

/-- Canonical linear equivalence `V ⧸ R.fixedSubmodule ≃ₗ[K] LinearMap.range (id - R)` induced
by `v ↦ v - R v`. -/
noncomputable def quotFixedSubmoduleEquivRangeIdSub (R : V ≃ₗ[K] V) :
    (V ⧸ R.toLinearMap.fixedSubmodule) ≃ₗ[K] LinearMap.range (LinearMap.id - R.toLinearMap) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext v
    rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, sub_eq_zero, eq_comm])).trans
    (LinearMap.quotKerEquivRange (LinearMap.id - R.toLinearMap))

@[simp] theorem quotFixedSubmoduleEquivRangeIdSub_apply (R : V ≃ₗ[K] V) (v : V) :
    (quotFixedSubmoduleEquivRangeIdSub R (Submodule.Quotient.mk v) : V) = v - R v :=
  rfl

/-- The range of `id - R` and the quotient `V ⧸ R.fixedSubmodule` have the same dimension. -/
theorem finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule (R : V ≃ₗ[K] V) :
    Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) =
      Module.finrank K (V ⧸ R.toLinearMap.fixedSubmodule) :=
  (quotFixedSubmoduleEquivRangeIdSub R).finrank_eq.symm

/-- `range (id - R)` is one-dimensional if and only if the fixed space of `R` has codimension
one. -/
theorem finrank_range_id_sub_eq_one_iff (R : V ≃ₗ[K] V) :
    Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) = 1 ↔
      Module.finrank K (V ⧸ R.toLinearMap.fixedSubmodule) = 1 := by
  rw [finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule]

/-- For a finite group representation `ρ`, `ρ g` is a pseudo-reflection if and only if its fixed
subspace `(ρ g).fixedSubmodule` has codimension one. -/
theorem isPseudoReflection_representation_iff {G : Type*} [Group G] [Finite G]
    (ρ : Representation K G V) (g : G) :
    IsPseudoReflection (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)) ↔
      Module.finrank K (V ⧸ (ρ g).fixedSubmodule) = 1 := by
  rw [isPseudoReflection_iff, finrank_range_id_sub_eq_one_iff]
  have hto : (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)).toLinearMap =
      ρ g := rfl
  rw [hto]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  refine ⟨orderOf g, orderOf_pos g, ?_⟩
  rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]

/-- The inverse of a pseudo-reflection is a pseudo-reflection. -/
theorem IsPseudoReflection.symm {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) :
    IsPseudoReflection R.symm := by
  rcases (isPseudoReflection_iff R).mp hR with ⟨⟨m, hm_pos, hm_pow⟩, hdim⟩
  rw [isPseudoReflection_iff]
  refine ⟨⟨m, hm_pos, ?_⟩, ?_⟩
  · change (R⁻¹) ^ m = 1
    rw [inv_pow, hm_pow, inv_one]
  · rw [finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule, R.fixedSubmodule_symm_eq,
      ← finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule]
    exact hdim

/-- A pseudo-reflection cannot be the identity automorphism. -/
theorem IsPseudoReflection.ne_one {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) : R ≠ 1 := by
  intro h
  have hdim := hR.2
  rw [h] at hdim
  have hzero : LinearMap.id - (1 : V ≃ₗ[K] V).toLinearMap = (0 : V →ₗ[K] V) :=
    sub_self LinearMap.id
  rw [hzero, LinearMap.range_zero, finrank_bot] at hdim
  exact zero_ne_one hdim

end PseudoReflectionDef

section ShephardToddSection

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- For a finite group `G`, `ρ.pseudoreflectionSubgroup` coincides with the subgroup generated by
all elements acting as pseudo-reflections in the sense of `IsPseudoReflection`. -/
theorem pseudoreflectionSubgroup_eq_closure_isPseudoReflection [Finite G]
    (ρ : Representation K G V) :
    ρ.pseudoreflectionSubgroup =
      Subgroup.closure
        {g : G | IsPseudoReflection
          (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g))} := by
  rw [Representation.pseudoreflectionSubgroup_def]
  congr 1
  ext g
  exact (isPseudoReflection_representation_iff ρ g).symm

/-- A finite group `G` has `ρ.pseudoreflectionSubgroup = ⊤` if and only if `G` is generated by
elements acting as `IsPseudoReflection`. -/
theorem pseudoreflectionSubgroup_eq_top_iff_closure_isPseudoReflection [Finite G]
    (ρ : Representation K G V) :
    ρ.pseudoreflectionSubgroup = ⊤ ↔
      Subgroup.closure
        {g : G | IsPseudoReflection
          (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g))} = ⊤ := by
  rw [pseudoreflectionSubgroup_eq_closure_isPseudoReflection]

/-- **Chevalley–Shephard–Todd theorem**: for a faithful finite-dimensional representation `ρ` of
a finite group `G` over a field `K` of characteristic zero, `G` is generated by pseudo-reflections
if and only if the invariant subalgebra `ρ.dual.symmetricAlgebraInvariants` is a polynomial algebra
on `finrank K V` homogeneous invariants of positive degree. -/
theorem chevalley_shephard_todd [CharZero K] [Finite G] [FiniteDimensional K V]
    (ρ : Representation K G V) (hρ : Function.Injective ρ) :
    Subgroup.closure
        {g : G | IsPseudoReflection
          (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g))} = ⊤ ↔
      ∃ f : Fin (Module.finrank K V) → ρ.dual.symmetricAlgebraInvariants,
        (∀ i, ∃ d > 0, (f i : SymmetricAlgebra K (Module.Dual K V)) ∈
          homogeneousSubmodule K (Module.Dual K V) d) ∧
          Function.Bijective (MvPolynomial.aeval (R := K) f) := by
  rw [← pseudoreflectionSubgroup_eq_top_iff_closure_isPseudoReflection]
  exact ρ.pseudoreflectionSubgroup_eq_top_iff_exists_bijective_aeval_symmetricAlgebraInvariants_dual
    hρ

end ShephardToddSection

section DualAut

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The induced contragredient automorphism on `Module.Dual K V` associated to `R : V ≃ₗ[K] V`,
defined by `dualAut R x v = x (R.symm v)`. -/
def dualAut (R : V ≃ₗ[K] V) : Module.Dual K V ≃ₗ[K] Module.Dual K V :=
  R.symm.dualMap

/-- Definitional unfolding of `dualAut`. -/
theorem dualAut_def (R : V ≃ₗ[K] V) : dualAut R = R.symm.dualMap := rfl

@[simp, grind =] theorem dualAut_apply (R : V ≃ₗ[K] V) (x : Module.Dual K V) (v : V) :
    dualAut R x v = x (R.symm v) :=
  rfl

@[simp] theorem dualAut_one : dualAut (1 : V ≃ₗ[K] V) = 1 :=
  LinearEquiv.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem dualAut_mul (R₁ R₂ : V ≃ₗ[K] V) : dualAut (R₁ * R₂) = dualAut R₁ * dualAut R₂ :=
  LinearEquiv.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem dualAut_pow (R : V ≃ₗ[K] V) (m : ℕ) : dualAut (R ^ m) = dualAut R ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, dualAut_mul, ih, pow_succ]

/-- For any representation `ρ` and group element `g`, `dualAut` of the `V`-automorphism `ρ g`
coincides with the contragredient automorphism `ρ.dual g`. -/
theorem dualAut_representation {G : Type*} [Group G] (ρ : Representation K G V) (g : G) :
    dualAut (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)) =
      LinearMap.GeneralLinearGroup.generalLinearEquiv K (Module.Dual K V)
        (ρ.dual.asGroupHom g) := by
  ext x v
  change x ((LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)).symm v) =
    (ρ.dual g x) v
  have hsymm : (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)).symm v =
      ρ g⁻¹ v := by
    have hinv : (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)).symm =
        LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g⁻¹) := by
      rw [map_inv, map_inv]; rfl
    rw [hinv]
    rfl
  rw [hsymm]
  simp [Representation.dual_apply, Module.Dual.transpose_apply]

end DualAut

/-- A pseudo-reflection on `V` induces a pseudo-reflection `dualAut R` on `Module.Dual K V`. -/
theorem IsPseudoReflection.dualAut {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) :
    IsPseudoReflection (Papers.arxiv_2403_05339.dualAut R) := by
  rcases (isPseudoReflection_iff R).mp hR with ⟨⟨m, hm_pos, hm_pow⟩, hdim⟩
  rw [isPseudoReflection_iff]
  refine ⟨⟨m, hm_pos, ?_⟩, ?_⟩
  · rw [← dualAut_pow, hm_pow, dualAut_one]
  · have hlin :
        (Papers.arxiv_2403_05339.dualAut R).toLinearMap = R.symm.toLinearMap.dualMap :=
      rfl
    rw [finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule, hlin,
      LinearMap.finrank_quotient_fixedSubmodule_dualMap, R.fixedSubmodule_symm_eq,
      ← finrank_range_id_sub_eq_finrank_quotient_fixedSubmodule]
    exact hdim

end Preliminary

/-! ### Section 2.2: Pseudo-Reflections Induced by Twisted Deviations and Theorem A -/

section TwistedDeviations

/-- A twisted derivation with respect to `LinearMap.id` on an `R`-algebra `A` is an ordinary
`R`-derivation. -/
theorem isTwistedDerivation_id_iff_exists_derivation {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : A →ₗ[R] A) :
    IsTwistedDerivation (LinearMap.id : A →ₗ[R] A) D ↔
      ∃ d : Derivation R A A, d.toLinearMap = D := by
  refine ⟨fun hD ↦ ?_, ?_⟩
  · have h1 : D 1 = 0 := by
      have hmul := hD 1 1
      simp only [mul_one, one_mul, LinearMap.id_apply] at hmul
      exact left_eq_add.mp hmul
    refine ⟨{ toLinearMap := D
              map_one_eq_zero' := h1
              leibniz' := fun a b ↦ by
                have h := hD a b
                simp only [LinearMap.id_apply] at h
                rw [h, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b (D a)] }, rfl⟩
  · rintro ⟨d, rfl⟩ x y
    simpa [LinearMap.id_apply, smul_eq_mul, mul_comm] using (d.leibniz x y).trans (add_comm _ _)

section RankOneDecomp

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For any pseudo-reflection `R` on `V` and nonzero `vR ∈ range (id - R)`, there exists a unique
functional `ΔV : Module.Dual K V` such that `v - R v = ΔV v • vR` for all `v : V`. -/
theorem exists_dual_decomp_of_isPseudoReflection {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {vR : V} (hvR_mem : vR ∈ LinearMap.range (LinearMap.id - R.toLinearMap))
    (hvR_ne : vR ≠ 0) :
    ∃! ΔV : Module.Dual K V, ∀ v : V, v - R v = ΔV v • vR := by
  obtain ⟨w, _, hw⟩ := finrank_eq_one_iff'.mp hR.2
  obtain ⟨c₀, hc₀⟩ := hw ⟨vR, hvR_mem⟩
  have hc₀_ne : c₀ ≠ 0 := by
    rintro rfl
    apply hvR_ne
    simpa using congrArg Subtype.val hc₀.symm
  have hex : ∀ v : V, ∃ c : K, v - R v = c • vR := fun v ↦ by
    obtain ⟨c, hc⟩ := hw ⟨v - R v, ⟨v, rfl⟩⟩
    refine ⟨c * c₀⁻¹, ?_⟩
    have hval := congrArg Subtype.val hc
    have hval0 := congrArg Subtype.val hc₀
    simp only [SetLike.val_smul] at hval hval0
    rw [← hval0, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one, hval]
  let f : V → K := fun v ↦ (hex v).choose
  have hf : ∀ v : V, v - R v = f v • vR := fun v ↦ (hex v).choose_spec
  let ΔV : Module.Dual K V :=
    { toFun := f
      map_add' := fun u v ↦ by
        refine smul_left_injective K hvR_ne ?_
        dsimp only
        rw [add_smul, ← hf u, ← hf v, ← hf (u + v), map_add]
        abel
      map_smul' := fun r v ↦ by
        refine smul_left_injective K hvR_ne ?_
        dsimp only
        rw [RingHom.id_apply, smul_assoc, ← hf v, ← hf (r • v), map_smul, smul_sub] }
  refine ⟨ΔV, hf, fun Δ' hΔ' ↦ LinearMap.ext fun v ↦ smul_left_injective K hvR_ne ?_⟩
  change Δ' v • vR = f v • vR
  rw [← hΔ' v, ← hf v]

private theorem exists_dual_apply_eq_one {w : V} (hw : w ≠ 0) :
    ∃ x : Module.Dual K V, x w = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ w ≠ 0 := by
    by_contra! h
    exact hw ((Module.forall_dual_apply_eq_zero_iff K w).mp h)
  exact ⟨(φ w)⁻¹ • φ, by simp [hφ]⟩

/-- For any pseudo-reflection `R` on `V` and nonzero `lR ∈ range (id - dualAut R)`, there exists
a unique vector `ΔR : V` such that `x - dualAut R x = x ΔR • lR` for all `x : Module.Dual K V`. -/
theorem exists_eval_decomp_of_isPseudoReflection {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    ∃! ΔR : V, ∀ x : Module.Dual K V, x - dualAut R x = x ΔR • lR := by
  have hdim_symm : Module.finrank K (LinearMap.range (LinearMap.id - R.symm.toLinearMap)) = 1 :=
    hR.symm.2
  obtain ⟨w0, hw0_ne, _⟩ := finrank_eq_one_iff'.mp hdim_symm
  have hw_ne : (w0 : V) ≠ 0 := Subtype.coe_ne_coe.mpr hw0_ne
  obtain ⟨φ, hφ, _⟩ := exists_dual_decomp_of_isPseudoReflection hR.symm w0.2 hw_ne
  have hstep : ∀ x : Module.Dual K V, x - dualAut R x = x (w0 : V) • φ := fun x ↦ by
    ext v
    simp only [LinearMap.sub_apply, dualAut_apply, ← map_sub, hφ v, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_comm]
  obtain ⟨x0, hx0⟩ := exists_dual_apply_eq_one (K := K) hw_ne
  have hφ_mem : φ ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap) :=
    ⟨x0, by simpa [hx0] using hstep x0⟩
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp hR.dualAut.2
  obtain ⟨c1, hc1⟩ := hu ⟨lR, hlR_mem⟩
  obtain ⟨c2, hc2⟩ := hu ⟨φ, hφ_mem⟩
  have hc1_ne : c1 ≠ 0 := by
    rintro rfl
    apply hlR_ne
    simpa using congrArg Subtype.val hc1.symm
  have hφ_eq : φ = (c2 * c1⁻¹) • lR := by
    have hv1 := congrArg Subtype.val hc1
    have hv2 := congrArg Subtype.val hc2
    simp only [SetLike.val_smul] at hv1 hv2
    rw [← hv1, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one, hv2]
  have hspec : ∀ x : Module.Dual K V, x - dualAut R x = x ((c2 * c1⁻¹) • (w0 : V)) • lR :=
    fun x ↦ by rw [hstep x, hφ_eq, smul_smul, map_smul, smul_eq_mul, mul_comm]
  refine ⟨(c2 * c1⁻¹) • (w0 : V), hspec, fun Δ hΔ ↦ ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro x
  rw [map_sub, sub_eq_zero]
  exact smul_left_injective K hlR_ne ((hΔ x).symm.trans (hspec x))

/-- The unique vector `Δ_R ∈ V` associated to a pseudo-reflection `R` and nonzero
`lR ∈ range (id - dualAut R)` via `x - dualAut R x = x Δ_R • lR`. -/
noncomputable def evalDecompVec {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) : V :=
  (exists_eval_decomp_of_isPseudoReflection hR hlR_mem hlR_ne).exists.choose

theorem evalDecompVec_spec {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) (x : Module.Dual K V) :
    x - dualAut R x = x (evalDecompVec hR hlR_mem hlR_ne) • lR :=
  (exists_eval_decomp_of_isPseudoReflection hR hlR_mem hlR_ne).exists.choose_spec x

theorem evalDecompVec_eq {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) {Δ : V} (hΔ : ∀ x : Module.Dual K V, x - dualAut R x = x Δ • lR) :
    Δ = evalDecompVec hR hlR_mem hlR_ne :=
  (exists_eval_decomp_of_isPseudoReflection hR hlR_mem hlR_ne).unique hΔ
    (evalDecompVec_spec hR hlR_mem hlR_ne)

theorem evalDecompVec_ne_zero {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) : evalDecompVec hR hlR_mem hlR_ne ≠ 0 := by
  intro h0
  have h1 : dualAut R = 1 := by
    ext x v
    have hx := evalDecompVec_spec hR hlR_mem hlR_ne x
    rw [h0, map_zero, zero_smul, sub_eq_zero] at hx
    exact congrFun (congrArg DFunLike.coe hx.symm) v
  exact hR.dualAut.ne_one h1

end RankOneDecomp

section CoordRingExt

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Algebra automorphism of the coordinate ring `SymmetricAlgebra K (Module.Dual K V)` induced by
`R : V ≃ₗ[K] V` via `dualAut R`. -/
noncomputable def coordRingAut (R : V ≃ₗ[K] V) :
    SymmetricAlgebra K (Module.Dual K V) ≃ₐ[K] SymmetricAlgebra K (Module.Dual K V) :=
  SymmetricAlgebra.mapEquiv K (dualAut R)

/-- Definitional unfolding of `coordRingAut`. -/
theorem coordRingAut_def (R : V ≃ₗ[K] V) :
    coordRingAut R = SymmetricAlgebra.mapEquiv K (dualAut R) := rfl

@[simp, grind =] theorem coordRingAut_apply (R : V ≃ₗ[K] V)
    (f : SymmetricAlgebra K (Module.Dual K V)) :
    coordRingAut R f = SymmetricAlgebra.map K (dualAut R).toLinearMap f := by
  rw [coordRingAut_def, SymmetricAlgebra.mapEquiv_apply]

theorem coordRingAut_ι (R : V ≃ₗ[K] V) (x : Module.Dual K V) :
    coordRingAut R (SymmetricAlgebra.ι K (Module.Dual K V) x) =
      SymmetricAlgebra.ι K (Module.Dual K V) (dualAut R x) := by
  simp

theorem coordRingAut_representation {G : Type*} [Group G] (ρ : Representation K G V) (g : G)
    (f : SymmetricAlgebra K (Module.Dual K V)) :
    coordRingAut (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)) f =
      ρ.dual.symmetricAlgebra g f := by
  rw [coordRingAut_apply, dualAut_representation, Representation.symmetricAlgebra_apply]
  rfl

end CoordRingExt

section Theorem27AndRemark28

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The divided-difference twisted derivation `D_R` on `SymmetricAlgebra K (Module.Dual K V)`
induced by a pseudo-reflection `R` and nonzero `lR ∈ range (id - dualAut R)`. -/
noncomputable def pseudoReflectionTwistedDeriv {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    SymmetricAlgebra K (Module.Dual K V) →ₗ[K] SymmetricAlgebra K (Module.Dual K V) :=
  SymmetricAlgebra.dividedDifference (dualAut R).toLinearMap lR
    (fun x ↦ Submodule.mem_span_singleton.mpr
      ⟨x (evalDecompVec hR hlR_mem hlR_ne), (evalDecompVec_spec hR hlR_mem hlR_ne x).symm⟩)
    (SymmetricAlgebra.isLeftRegular_ι hlR_ne)

/-- Characterization of `pseudoReflectionTwistedDeriv`: `D_R f = g ↔ ι lR * g = f - R(f)`. -/
theorem pseudoReflectionTwistedDeriv_eq_iff {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) (f g : SymmetricAlgebra K (Module.Dual K V)) :
    pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne f = g ↔
      SymmetricAlgebra.ι K (Module.Dual K V) lR * g = f - coordRingAut R f := by
  rw [pseudoReflectionTwistedDeriv, SymmetricAlgebra.dividedDifference_eq_iff, coordRingAut_apply]

/-- Defining equation `R(f) = f - D_R(f) * ι lR` for `pseudoReflectionTwistedDeriv`. -/
theorem coordRingAut_eq_sub_twistedDeriv_mul {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) (f : SymmetricAlgebra K (Module.Dual K V)) :
    coordRingAut R f =
      f - pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne f *
        SymmetricAlgebra.ι K (Module.Dual K V) lR := by
  have h := (pseudoReflectionTwistedDeriv_eq_iff hR hlR_mem hlR_ne f _).mp rfl
  rw [mul_comm] at h
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  exact h

/-- `pseudoReflectionTwistedDeriv` is a twisted derivation with respect to `coordRingAut R`. -/
theorem isTwistedDerivation_pseudoReflectionTwistedDeriv {R : V ≃ₗ[K] V}
    (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    IsTwistedDerivation (coordRingAut R).toLinearMap
      (pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne) := by
  intro f g
  simpa [pseudoReflectionTwistedDeriv, coordRingAut_apply] using
    SymmetricAlgebra.dividedDifference_mul
      (hσ := fun x ↦ Submodule.mem_span_singleton.mpr
        ⟨x (evalDecompVec hR hlR_mem hlR_ne), (evalDecompVec_spec hR hlR_mem hlR_ne x).symm⟩)
      (hℓ := SymmetricAlgebra.isLeftRegular_ι hlR_ne) f g

/-- **Main existence and uniqueness theorem for twisted deviations of a pseudo-reflection**:
there exists a unique `K`-linear map `D_R` on `SymmetricAlgebra K (Module.Dual K V)` that is a
twisted derivation with respect to `coordRingAut R` and satisfies `R(f) = f - D_R(f) * ι lR`
for all `f`. -/
theorem existsUnique_twistedDeriv_of_isPseudoReflection {R : V ≃ₗ[K] V}
    (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    ∃! D : SymmetricAlgebra K (Module.Dual K V) →ₗ[K]
        SymmetricAlgebra K (Module.Dual K V),
      IsTwistedDerivation (coordRingAut R).toLinearMap D ∧
        ∀ f, coordRingAut R f = f - D f * SymmetricAlgebra.ι K (Module.Dual K V) lR := by
  refine ⟨pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne,
    ⟨isTwistedDerivation_pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne,
      coordRingAut_eq_sub_twistedDeriv_mul hR hlR_mem hlR_ne⟩,
    fun D' ⟨_, hD'⟩ ↦ LinearMap.ext fun f ↦ ?_⟩
  rw [eq_comm, pseudoReflectionTwistedDeriv_eq_iff, hD' f, mul_comm]
  ring

/-- Remark (first claim): on degree-one elements `ι x`, `D_R` evaluates as the scalar `x Δ_R`. -/
@[simp] theorem pseudoReflectionTwistedDeriv_ι {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) (x : Module.Dual K V) :
    pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne
        (SymmetricAlgebra.ι K (Module.Dual K V) x) =
      algebraMap K (SymmetricAlgebra K (Module.Dual K V))
        (x (evalDecompVec hR hlR_mem hlR_ne)) := by
  rw [pseudoReflectionTwistedDeriv, SymmetricAlgebra.dividedDifference_ι
    (evalDecompVec_spec hR hlR_mem hlR_ne x)]

/-- Repaired Remark (second claim): the rank-one operator `x ↦ x - (x Δ_R) • l_R` on `V*`
coincides with `dualAut R`. -/
theorem id_sub_eval_smulRight_eq_dualAut {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    LinearMap.id -
        LinearMap.smulRight (Module.Dual.eval K V (evalDecompVec hR hlR_mem hlR_ne)) lR =
      (dualAut R).toLinearMap := by
  ext x v
  have hx := evalDecompVec_spec hR hlR_mem hlR_ne x
  have hxv : x v - (dualAut R x) v = (x (evalDecompVec hR hlR_mem hlR_ne) • lR) v :=
    congrArg (fun φ : Module.Dual K V ↦ φ v) hx
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    Module.Dual.eval_apply, LinearEquiv.coe_coe]
  rw [← hxv]
  abel

/-- Repaired Remark (second claim): restoring the factor `l_R`, the map `x ↦ x - (x Δ_R) • l_R`
is indeed the pseudo-reflection `dualAut R` on `V*`. -/
theorem isPseudoReflection_id_sub_eval_smulRight {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    ∃ R' : Module.Dual K V ≃ₗ[K] Module.Dual K V,
      R'.toLinearMap =
        LinearMap.id -
          LinearMap.smulRight (Module.Dual.eval K V (evalDecompVec hR hlR_mem hlR_ne)) lR ∧
      IsPseudoReflection R' :=
  ⟨dualAut R, (id_sub_eval_smulRight_eq_dualAut hR hlR_mem hlR_ne).symm, hR.dualAut⟩

/-- Source-discrepancy witness (first part): `LinearMap.id - D_R` does not preserve the degree-one
subspace `ι(V*)` in `SymmetricAlgebra K (Module.Dual K V)`. -/
theorem not_mapsTo_range_ι_id_sub_pseudoReflectionTwistedDeriv {R : V ≃ₗ[K] V}
    (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    ¬ ∀ x : Module.Dual K V,
      ((LinearMap.id : Module.End K (SymmetricAlgebra K (Module.Dual K V))) -
          pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne)
        (SymmetricAlgebra.ι K (Module.Dual K V) x) ∈
          LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K V)) := by
  intro hmap
  obtain ⟨x, hx⟩ := exists_dual_apply_eq_one (K := K) (evalDecompVec_ne_zero hR hlR_mem hlR_ne)
  obtain ⟨y, hy⟩ := hmap x
  rw [LinearMap.sub_apply, LinearMap.id_apply, pseudoReflectionTwistedDeriv_ι, hx, map_one] at hy
  have haug := congrArg (SymmetricAlgebra.algebraMapInv (R := K) (M := Module.Dual K V)) hy
  simp only [map_sub, SymmetricAlgebra.algebraMapInv_ι, map_one, zero_sub] at haug
  exact neg_ne_zero.mpr one_ne_zero haug.symm

/-- Iterates of `LinearMap.id - D_R` act on degree-one elements `ι x` by unipotent translation
`ι x - m • x(Δ_R)`. -/
theorem pow_id_sub_pseudoReflectionTwistedDeriv_ι {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R)
    {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) (x : Module.Dual K V) (m : ℕ) :
    (((LinearMap.id : Module.End K (SymmetricAlgebra K (Module.Dual K V))) -
          pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne) ^ m)
        (SymmetricAlgebra.ι K (Module.Dual K V) x) =
      SymmetricAlgebra.ι K (Module.Dual K V) x -
        algebraMap K (SymmetricAlgebra K (Module.Dual K V))
          ((m : K) * x (evalDecompVec hR hlR_mem hlR_ne)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sub]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, pseudoReflectionTwistedDeriv_ι]
    have halg :
        pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne
          (algebraMap K (SymmetricAlgebra K (Module.Dual K V))
            ((m : K) * x (evalDecompVec hR hlR_mem hlR_ne))) = 0 := by
      simp [pseudoReflectionTwistedDeriv]
    rw [halg, sub_zero, Nat.cast_succ, add_mul, one_mul, map_add]
    abel

/-- Source-discrepancy witness (second part): in characteristic zero, `LinearMap.id - D_R` has
infinite order (no positive power equals `1`). -/
theorem pow_id_sub_pseudoReflectionTwistedDeriv_ne_one [CharZero K] {R : V ≃ₗ[K] V}
    (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) {m : ℕ} (hm : 0 < m) :
    ((LinearMap.id : Module.End K (SymmetricAlgebra K (Module.Dual K V))) -
        pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne) ^ m ≠ 1 := by
  intro hpow
  obtain ⟨x, hx⟩ := exists_dual_apply_eq_one (K := K) (evalDecompVec_ne_zero hR hlR_mem hlR_ne)
  have h1 := LinearMap.congr_fun hpow (SymmetricAlgebra.ι K (Module.Dual K V) x)
  rw [pow_id_sub_pseudoReflectionTwistedDeriv_ι, hx, mul_one, one_apply_eq_self] at h1
  have haug := congrArg (SymmetricAlgebra.algebraMapInv (R := K) (M := Module.Dual K V)) h1
  simp only [map_sub, SymmetricAlgebra.algebraMapInv_ι, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at haug
  exact hm.ne' haug

end Theorem27AndRemark28

section TheoremA

/-- **Theorem A(b)**: every pseudo-reflection `R` on `V` (with nonzero
`lR ∈ range (id - dualAut R)`) induces a left-Alia algebra on the coordinate ring
`SymmetricAlgebra K (Module.Dual K V)`. -/
theorem isLeftAlia_pseudoReflectionBracket {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : V ≃ₗ[K] V} (hR : IsPseudoReflection R) {lR : Module.Dual K V}
    (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
    (hlR_ne : lR ≠ 0) :
    IsLeftAlia (twistedBracket (coordRingAut R).toLinearMap
      (pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne)) :=
  (isTwistedDerivation_pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne).isLeftAlia_twistedBracket

/-- **Chevalley-theorem corollary to Theorem A**: when a finite group `G` acts faithfully on a
finite-dimensional vector space `V` over a characteristic-zero field `K` and the invariant algebra
`S^G` is a polynomial algebra on `finrank K V` homogeneous invariants of positive degree, `G` is
generated by pseudo-reflections and every pseudo-reflection generator `g ∈ G` induces a left-Alia
algebra structure on `S = SymmetricAlgebra K (Module.Dual K V)`. -/
theorem chevalley_generators_induce_leftAlia {K G V : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
    (hρ : Function.Injective ρ)
    (hpoly : ∃ f : Fin (Module.finrank K V) → ρ.dual.symmetricAlgebraInvariants,
      (∀ i, ∃ d > 0, (f i : SymmetricAlgebra K (Module.Dual K V)) ∈
        homogeneousSubmodule K (Module.Dual K V) d) ∧
        Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Subgroup.closure
        {g : G | IsPseudoReflection
          (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g))} = ⊤ ∧
      ∀ g : G, IsPseudoReflection
          (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)) →
        ∃ D : SymmetricAlgebra K (Module.Dual K V) →ₗ[K]
            SymmetricAlgebra K (Module.Dual K V),
          IsTwistedDerivation (ρ.dual.symmetricAlgebra g) D ∧
            IsLeftAlia (twistedBracket (ρ.dual.symmetricAlgebra g) D) := by
  refine ⟨(chevalley_shephard_todd ρ hρ).mpr hpoly, fun g hg ↦ ?_⟩
  let R := LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)
  obtain ⟨lR0, hlR0_ne, _⟩ := finrank_eq_one_iff'.mp hg.dualAut.2
  have hlR_ne : (lR0 : Module.Dual K V) ≠ 0 := Subtype.coe_ne_coe.mpr hlR0_ne
  refine ⟨pseudoReflectionTwistedDeriv hg lR0.2 hlR_ne, ?_, ?_⟩
  · have hcomp : (coordRingAut R).toLinearMap = ρ.dual.symmetricAlgebra g :=
      LinearMap.ext fun p ↦ coordRingAut_representation ρ g p
    rw [← hcomp]
    exact isTwistedDerivation_pseudoReflectionTwistedDeriv hg lR0.2 hlR_ne
  · have hcomp : (coordRingAut R).toLinearMap = ρ.dual.symmetricAlgebra g :=
      LinearMap.ext fun p ↦ coordRingAut_representation ρ g p
    rw [← hcomp]
    exact isLeftAlia_pseudoReflectionBracket hg lR0.2 hlR_ne

end TheoremA

end TwistedDeviations

/-! ### Example 3.5: Reflection on `K[x₁, x₂, x₃]` and Concrete Discrepancy Witness -/

section Example35

/-- The coordinate-swap reflection on `Fin 3 → K` exchanging indices `0` and `1` and fixing `2`. -/
def swapReflection3 (K : Type*) [CommRing K] : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := v ∘ Equiv.swap 0 1
  invFun v := v ∘ Equiv.swap 0 1
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `swapReflection3`. -/
theorem swapReflection3_def (K : Type*) [CommRing K] (v : Fin 3 → K) :
    swapReflection3 K v = v ∘ Equiv.swap 0 1 := rfl

@[simp, grind =] theorem swapReflection3_apply (K : Type*) [CommRing K] (v : Fin 3 → K)
    (i : Fin 3) : swapReflection3 K v i = v (Equiv.swap 0 1 i) := rfl

@[simp] theorem swapReflection3_sq (K : Type*) [CommRing K] : swapReflection3 K ^ 2 = 1 := by
  ext v i
  simp [sq]

/-- `swapReflection3 K` is a pseudo-reflection over any field `K`. -/
theorem isPseudoReflection_swapReflection3 (K : Type*) [Field K] :
    IsPseudoReflection (swapReflection3 K) := by
  rw [isPseudoReflection_iff]
  refine ⟨⟨2, by omega, swapReflection3_sq K⟩, ?_⟩
  let w : Fin 3 → K := ![1, -1, 0]
  have hw_ne : w ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [w] at h0
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hrange : LinearMap.range (LinearMap.id - (swapReflection3 K).toLinearMap) = K ∙ w := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨v 0 - v 1, ?_⟩
      ext i
      fin_cases i <;> simp [w, h2]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![1, 0, 0], ?_⟩
      ext i
      fin_cases i <;> simp [w, h2]
  rw [hrange, finrank_span_singleton hw_ne]

/-- The algebra automorphism `R : K[x₁, x₂, x₃] →ₐ[K] K[x₁, x₂, x₃]` swapping `x₁` and `x₂` and
fixing `x₃`. -/
noncomputable def swapReflectionPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.rename (Equiv.swap 0 1)

/-- Definitional unfolding of `swapReflectionPoly`. -/
theorem swapReflectionPoly_def (K : Type*) [CommRing K] :
    swapReflectionPoly K = MvPolynomial.rename (Equiv.swap 0 1) := rfl

@[simp, grind =] theorem swapReflectionPoly_apply (K : Type*) [CommRing K]
    (f : MvPolynomial (Fin 3) K) :
    swapReflectionPoly K f = MvPolynomial.rename (Equiv.swap 0 1) f := rfl

theorem swapReflectionPoly_X (K : Type*) [CommRing K] (i : Fin 3) :
    swapReflectionPoly K (MvPolynomial.X i) = MvPolynomial.X (Equiv.swap 0 1 i) := by
  simp

/-- The linear form `x₁ - x₂` on `Fin 3 → K` used to construct the divided difference of
`swapReflection3 K`. -/
noncomputable def swapDiffForm (K : Type*) [Field K] : Module.Dual K (Fin 3 → K) :=
  (Pi.basisFun K (Fin 3)).dualBasis 0 - (Pi.basisFun K (Fin 3)).dualBasis 1

private theorem dualAut_swapReflection3_dualBasis (K : Type*) [Field K] (i : Fin 3) :
    dualAut (swapReflection3 K) ((Pi.basisFun K (Fin 3)).dualBasis i) =
      (Pi.basisFun K (Fin 3)).dualBasis (Equiv.swap 0 1 i) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [dualAut_apply]
  have hsymm : (swapReflection3 K).symm v = v ∘ Equiv.swap 0 1 := rfl
  rw [hsymm]
  simp [Pi.basisFun_repr]

/-- `swapDiffForm K` lies in the range of `id - dualAut (swapReflection3 K)`. -/
theorem swapDiffForm_mem (K : Type*) [Field K] :
    swapDiffForm K ∈
      LinearMap.range (LinearMap.id - (dualAut (swapReflection3 K)).toLinearMap) := by
  refine ⟨(Pi.basisFun K (Fin 3)).dualBasis 0, ?_⟩
  change (Pi.basisFun K (Fin 3)).dualBasis 0 -
      dualAut (swapReflection3 K) ((Pi.basisFun K (Fin 3)).dualBasis 0) = swapDiffForm K
  rw [dualAut_swapReflection3_dualBasis, Equiv.swap_apply_left]
  rfl

/-- `swapDiffForm K` is nonzero over any field `K`. -/
theorem swapDiffForm_ne_zero (K : Type*) [Field K] : swapDiffForm K ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h ![1, 0, 0]
  simp [swapDiffForm, Pi.basisFun_repr] at h0

/-- Under the basis isomorphism `Sym(V*) ≃ₐ[K] K[x₁, x₂, x₃]`, `coordRingAut (swapReflection3 K)`
corresponds to `swapReflectionPoly K`. -/
theorem equivMvPolynomial_coordRingAut_swapReflection3 (K : Type*) [Field K]
    (p : SymmetricAlgebra K (Module.Dual K (Fin 3 → K))) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3)).dualBasis
        (coordRingAut (swapReflection3 K) p) =
      swapReflectionPoly K
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3)).dualBasis p) := by
  rw [coordRingAut_apply, swapReflectionPoly_apply]
  exact SymmetricAlgebra.equivMvPolynomial_map _ _ (dualAut (swapReflection3 K)).toLinearMap
    (Equiv.swap 0 1) (dualAut_swapReflection3_dualBasis K) p

/-- The twisted derivation `D` on `K[x₁, x₂, x₃]` induced by the swap reflection `x₁ ↔ x₂`,
constructed by transporting `pseudoReflectionTwistedDeriv` along the dual-basis isomorphism. -/
noncomputable def swapTwistedDeriv (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3)).dualBasis).toLinearMap ∘ₗ
    pseudoReflectionTwistedDeriv (isPseudoReflection_swapReflection3 K) (swapDiffForm_mem K)
      (swapDiffForm_ne_zero K) ∘ₗ
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3)).dualBasis).symm.toLinearMap

private theorem X_zero_sub_X_one_ne_zero (K : Type*) [Field K] :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.aeval (![1, 0, 0] : Fin 3 → K)) h
  simp at h0

/-- Defining identity `swapReflectionPoly K f = f - swapTwistedDeriv K f * (X 0 - X 1)` on
`MvPolynomial (Fin 3) K`. -/
theorem swapReflectionPoly_eq_sub_swapTwistedDeriv_mul (K : Type*) [Field K]
    (f : MvPolynomial (Fin 3) K) :
    swapReflectionPoly K f = f - swapTwistedDeriv K f * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  let b := (Pi.basisFun K (Fin 3)).dualBasis
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hl : e (SymmetricAlgebra.ι K (Module.Dual K (Fin 3 → K)) (swapDiffForm K)) =
      MvPolynomial.X 0 - MvPolynomial.X 1 := by
    change e (SymmetricAlgebra.ι K (Module.Dual K (Fin 3 → K)) (b 0 - b 1)) =
      MvPolynomial.X 0 - MvPolynomial.X 1
    rw [map_sub, map_sub]
    simp only [e, SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis]
  have hp := coordRingAut_eq_sub_twistedDeriv_mul (isPseudoReflection_swapReflection3 K)
    (swapDiffForm_mem K) (swapDiffForm_ne_zero K) (e.symm f)
  have he := congrArg e hp
  rw [equivMvPolynomial_coordRingAut_swapReflection3, e.apply_symm_apply, map_sub,
    e.apply_symm_apply, map_mul, hl] at he
  simpa only [swapTwistedDeriv, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, e, b] using he

/-- Characterization of `swapTwistedDeriv`: `D f = g ↔ g * (X 0 - X 1) = f - R f`. -/
theorem swapTwistedDeriv_eq_iff (K : Type*) [Field K] (f g : MvPolynomial (Fin 3) K) :
    swapTwistedDeriv K f = g ↔
      g * (MvPolynomial.X 0 - MvPolynomial.X 1) = f - swapReflectionPoly K f := by
  have hspec := swapReflectionPoly_eq_sub_swapTwistedDeriv_mul K f
  have hmul : swapTwistedDeriv K f * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f - swapReflectionPoly K f := by
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    exact hspec
  refine ⟨fun h ↦ h ▸ hmul, fun h ↦ mul_right_cancel₀ (X_zero_sub_X_one_ne_zero K) ?_⟩
  rw [hmul, h]

/-- `swapTwistedDeriv K` is a twisted derivation on `MvPolynomial (Fin 3) K` with respect to
`swapReflectionPoly K`. -/
theorem isTwistedDerivation_swapTwistedDeriv (K : Type*) [Field K] :
    IsTwistedDerivation (swapReflectionPoly K).toLinearMap (swapTwistedDeriv K) := by
  intro f g
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3)).dualBasis
  have h := isTwistedDerivation_pseudoReflectionTwistedDeriv
    (isPseudoReflection_swapReflection3 K) (swapDiffForm_mem K) (swapDiffForm_ne_zero K)
    (e.symm f) (e.symm g)
  have he := congrArg e h
  simp only [map_add, map_mul, AlgEquiv.toLinearMap_apply] at he
  rw [equivMvPolynomial_coordRingAut_swapReflection3, e.apply_symm_apply,
    e.apply_symm_apply] at he
  simpa only [swapTwistedDeriv, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_mul, e] using he

@[simp] theorem swapTwistedDeriv_X_zero (K : Type*) [Field K] :
    swapTwistedDeriv K (MvPolynomial.X 0) = 1 := by
  rw [swapTwistedDeriv_eq_iff]
  simp

@[simp] theorem swapTwistedDeriv_X_one (K : Type*) [Field K] :
    swapTwistedDeriv K (MvPolynomial.X 1) = -1 := by
  rw [swapTwistedDeriv_eq_iff]
  simp

@[simp] theorem swapTwistedDeriv_X_two (K : Type*) [Field K] :
    swapTwistedDeriv K (MvPolynomial.X 2) = 0 := by
  rw [swapTwistedDeriv_eq_iff]
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp [h2]

/-- Example 3.5 formula for powers of `x₁`: `D(x₁^n) = ∑_{k < n} x₁^{n - 1 - k} x₂^k`. -/
theorem swapTwistedDeriv_X_zero_pow (K : Type*) [Field K] (n : ℕ) :
    swapTwistedDeriv K (MvPolynomial.X 0 ^ n) =
      ∑ k ∈ Finset.range n, MvPolynomial.X 0 ^ (n - 1 - k) * MvPolynomial.X 1 ^ k := by
  rw [swapTwistedDeriv_eq_iff]
  have hcomm := (Commute.all (MvPolynomial.X 1 : MvPolynomial (Fin 3) K)
    (MvPolynomial.X 0)).geom_sum₂_comm n
  have hmul := (Commute.all (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)
    (MvPolynomial.X 1)).geom_sum₂_mul n
  have hsum :
      (∑ k ∈ Finset.range n, MvPolynomial.X 0 ^ (n - 1 - k) * MvPolynomial.X 1 ^ k :
        MvPolynomial (Fin 3) K) =
      ∑ k ∈ Finset.range n, MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - 1 - k) := by
    rw [← hcomm]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]
  simpa [map_pow] using hmul

/-- Example 3.5 formula for powers of `x₂`: `D(x₂^n) = -∑_{k < n} x₁^{n - 1 - k} x₂^k`
(correcting the print typo `x_1^{n_2-1} x_2` for `x_1^{n_2-2} x_2` in line 535 of the source). -/
theorem swapTwistedDeriv_X_one_pow (K : Type*) [Field K] (n : ℕ) :
    swapTwistedDeriv K (MvPolynomial.X 1 ^ n) =
      -∑ k ∈ Finset.range n, MvPolynomial.X 0 ^ (n - 1 - k) * MvPolynomial.X 1 ^ k := by
  rw [swapTwistedDeriv_eq_iff, neg_mul]
  have h := (swapTwistedDeriv_eq_iff K (MvPolynomial.X 0 ^ n) _).mp
    (swapTwistedDeriv_X_zero_pow K n)
  simp only [map_pow, swapReflectionPoly_X, Equiv.swap_apply_left] at h
  rw [h]
  simp [sub_eq_neg_add]

/-- Example 3.5 formula for powers of `x₃`: `D(x₃^n) = 0`. -/
theorem swapTwistedDeriv_X_two_pow (K : Type*) [Field K] (n : ℕ) :
    swapTwistedDeriv K (MvPolynomial.X 2 ^ n) = 0 := by
  rw [swapTwistedDeriv_eq_iff]
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp [map_pow, h2]

/-- Example 3.5 monomial formula for `D(x₁^{n₁} x₂^{n₂} x₃^{n₃})`. -/
theorem swapTwistedDeriv_monomial (K : Type*) [Field K] (n₁ n₂ n₃ : ℕ) :
    swapTwistedDeriv K (MvPolynomial.X 0 ^ n₁ * MvPolynomial.X 1 ^ n₂ * MvPolynomial.X 2 ^ n₃) =
      (MvPolynomial.X 0 ^ n₂ *
          (∑ k ∈ Finset.range n₁, MvPolynomial.X 0 ^ (n₁ - 1 - k) * MvPolynomial.X 1 ^ k) -
        MvPolynomial.X 0 ^ n₁ *
          (∑ k ∈ Finset.range n₂, MvPolynomial.X 0 ^ (n₂ - 1 - k) * MvPolynomial.X 1 ^ k)) *
        MvPolynomial.X 2 ^ n₃ := by
  have hD := isTwistedDerivation_swapTwistedDeriv K
  rw [hD (MvPolynomial.X 0 ^ n₁ * MvPolynomial.X 1 ^ n₂) (MvPolynomial.X 2 ^ n₃)]
  simp only [AlgHom.toLinearMap_apply, swapTwistedDeriv_X_two_pow, mul_zero, add_zero]
  rw [mul_comm (MvPolynomial.X 0 ^ n₁) (MvPolynomial.X 1 ^ n₂),
    hD (MvPolynomial.X 1 ^ n₂) (MvPolynomial.X 0 ^ n₁)]
  simp only [AlgHom.toLinearMap_apply, map_pow, swapReflectionPoly_X, Equiv.swap_apply_right,
    swapTwistedDeriv_X_zero_pow, swapTwistedDeriv_X_one_pow, neg_mul]
  ring

/-- Example 3.5 bracket formula on monomials `[f, g]_R = f * D(g) - R(g) * D(f)`. -/
theorem twistedBracket_swapReflectionPoly_monomial (K : Type*) [Field K]
    (n₁ n₂ n₃ m₁ m₂ m₃ : ℕ) :
    twistedBracket (swapReflectionPoly K).toLinearMap (swapTwistedDeriv K)
        (MvPolynomial.X 0 ^ n₁ * MvPolynomial.X 1 ^ n₂ * MvPolynomial.X 2 ^ n₃)
        (MvPolynomial.X 0 ^ m₁ * MvPolynomial.X 1 ^ m₂ * MvPolynomial.X 2 ^ m₃) =
      (MvPolynomial.X 0 ^ n₁ * MvPolynomial.X 1 ^ n₂ *
          (MvPolynomial.X 0 ^ m₂ *
              (∑ k ∈ Finset.range m₁, MvPolynomial.X 0 ^ (m₁ - 1 - k) * MvPolynomial.X 1 ^ k) -
            MvPolynomial.X 0 ^ m₁ *
              (∑ k ∈ Finset.range m₂, MvPolynomial.X 0 ^ (m₂ - 1 - k) * MvPolynomial.X 1 ^ k)) -
        MvPolynomial.X 1 ^ m₁ * MvPolynomial.X 0 ^ m₂ *
          (MvPolynomial.X 0 ^ n₂ *
              (∑ k ∈ Finset.range n₁, MvPolynomial.X 0 ^ (n₁ - 1 - k) * MvPolynomial.X 1 ^ k) -
            MvPolynomial.X 0 ^ n₁ *
              (∑ k ∈ Finset.range n₂, MvPolynomial.X 0 ^ (n₂ - 1 - k) * MvPolynomial.X 1 ^ k))) *
        MvPolynomial.X 2 ^ (n₃ + m₃) := by
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp only [twistedBracket_apply, AlgHom.toLinearMap_apply, map_mul, map_pow,
    swapReflectionPoly_X, Equiv.swap_apply_left, Equiv.swap_apply_right, h2,
    swapTwistedDeriv_monomial]
  rw [pow_add]
  ring

/-- Example 3.5 conclusion: `(K[x₁, x₂, x₃], [·, ·]_R)` is a left-Alia algebra. -/
theorem isLeftAlia_swapBracket (K : Type*) [Field K] :
    IsLeftAlia (twistedBracket (swapReflectionPoly K).toLinearMap (swapTwistedDeriv K)) :=
  (isTwistedDerivation_swapTwistedDeriv K).isLeftAlia_twistedBracket

end Example35

section Remark28Counterexample

private def swapPermRep (K : Type*) [CommRing K] :
    Representation K (Equiv.Perm (Fin 2)) (Fin 2 → K) where
  toFun σ :=
    { toFun := fun v i ↦ v (σ.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; rfl
  map_mul' σ τ := by ext v i; rfl

/-- Concrete witness for the Remark 2.8 discrepancy satisfying every standing assumption of
`arXiv:2403.05339v1` (`IsAlgClosed K`, `CharZero K`, finite `G`, faithful `ρ`, finite-dimensional
`V`, and a pseudo-reflection `R` of `ρ`): `I - D_R` neither preserves `ι(V*)` nor has finite order.
-/
theorem remark28_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K)
      (G : Type) (_ : Group G) (_ : Finite G)
      (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : Representation K G V) (_ : Function.Injective ρ)
      (R : V ≃ₗ[K] V) (hR : IsPseudoReflection R)
      (lR : Module.Dual K V)
      (hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap))
      (hlR_ne : lR ≠ 0),
      (∃ g : G, LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g) = R) ∧
      (¬ ∀ x : Module.Dual K V,
        ((LinearMap.id : Module.End K (SymmetricAlgebra K (Module.Dual K V))) -
            pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne)
          (SymmetricAlgebra.ι K (Module.Dual K V) x) ∈
            LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K V))) ∧
      (∀ m : ℕ, 0 < m →
        ((LinearMap.id : Module.End K (SymmetricAlgebra K (Module.Dual K V))) -
            pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne) ^ m ≠ 1) := by
  let K := AlgebraicClosure ℚ
  let G := Equiv.Perm (Fin 2)
  let V := Fin 2 → K
  let ρ := swapPermRep K
  have hρ : Function.Injective ρ := by
    intro σ τ h
    refine Equiv.ext fun i ↦ ?_
    let ei : V := Pi.single i (1 : K)
    have hi := LinearMap.congr_fun h ei
    have h0 := congrFun hi (σ i)
    change ei (σ.symm (σ i)) = ei (τ.symm (σ i)) at h0
    simp only [ei, Equiv.symm_apply_apply, Pi.single_apply] at h0
    by_cases heq : i = τ.symm (σ i)
    · exact ((Equiv.eq_symm_apply τ).mp heq).symm
    · have hne : τ.symm (σ i) ≠ i := Ne.symm heq
      simp [hne] at h0
  let s : G := Equiv.swap 0 1
  let R := LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom s)
  have hR_sq : R ^ 2 = 1 := by
    rw [← map_pow, ← map_pow]
    have hs2 : s ^ 2 = 1 := by decide
    rw [hs2, map_one, map_one]
  let w : V := ![1, -1]
  have hw_ne : w ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    change (1 : K) = 0 at h0
    exact one_ne_zero h0
  have hrange : LinearMap.range (LinearMap.id - R.toLinearMap) = K ∙ w := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨v 0 - v 1, ?_⟩
      ext i
      change (v 0 - v 1) * w i = v i - v (s.symm i)
      fin_cases i
      · simp [w, s]
      · simp [w, s]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![1, 0], ?_⟩
      ext i
      change (![1, 0] : V) i - (![1, 0] : V) (s.symm i) = w i
      fin_cases i
      · simp [w, s]
      · simp [w, s]
  have hR : IsPseudoReflection R :=
    ⟨⟨2, by omega, hR_sq⟩, by rw [hrange, finrank_span_singleton hw_ne]⟩
  let lR : Module.Dual K V :=
    LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0 -
      LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 1
  have hlR_mem : lR ∈ LinearMap.range (LinearMap.id - (dualAut R).toLinearMap) := by
    refine ⟨LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0, ?_⟩
    refine LinearMap.ext fun v ↦ ?_
    have hR_symm : R.symm v = v ∘ s := by
      have hs_inv : s⁻¹ = s := by decide
      have hinv : R.symm =
          LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom s⁻¹) := by
        rw [map_inv, map_inv]; rfl
      rw [hinv, hs_inv]
      ext i
      change v (s.symm i) = v (s i)
      rw [Equiv.symm_swap]
    change v 0 - (R.symm v) 0 = v 0 - v 1
    have hs0 : s 0 = 1 := by decide
    rw [hR_symm, Function.comp_apply, hs0]
  have hlR_ne : lR ≠ 0 := by
    intro h
    have h0 := LinearMap.congr_fun h ![1, 0]
    change (1 : K) - 0 = 0 at h0
    simp at h0
  exact ⟨K, inferInstance, inferInstance, inferInstance,
    G, inferInstance, inferInstance,
    V, inferInstance, inferInstance, inferInstance,
    ρ, hρ, R, hR, lR, hlR_mem, hlR_ne,
    ⟨s, rfl⟩,
    not_mapsTo_range_ι_id_sub_pseudoReflectionTwistedDeriv hR hlR_mem hlR_ne,
    fun _ hm ↦ pow_id_sub_pseudoReflectionTwistedDeriv_ne_one hR hlR_mem hlR_ne hm⟩

end Remark28Counterexample

end Papers.arxiv_2403_05339
