module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Brzeziński, Jan Stevens, "On
   unsolvable equations of prime degree", arXiv:2406.14221, https://arxiv.org/abs/2406.14221v3,
   DOI: https://doi.org/10.1080/00029890.2026.2660614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14221.Defs
public import Mathlib.FieldTheory.Galois.Basic

import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Field Extension Preliminaries, Binomial Splitting Fields, and Auxiliary Lemmas

Formalization of Sections 2.2 and 2.3 (plus Proposition 16 of Section 4) of Juliusz Brzeziński
and Jan Stevens, *On unsolvable equations of prime degree* (`arXiv:2406.14221`), under standard
Lean axioms.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Lemma 3 (`\label{lemSimpleExtension}`, line 434): `simple_extension_finrank`,
    `simple_extension_powerBasis`, `simple_extension_powerBasis_apply`,
    `simple_extension_unique_repr`.
  - Lemma 4 (`\label{lemTowerLaw}`, line 442): `tower_law`.
  - Lemma 5 (`\label{lemIsomorphism}`, line 468): `isomorphism_simple_root`,
    `isomorphism_splitting_field`.
  - Lemma 6 (`\label{lemIsoTwo}`, line 484) & Remark 7 (`\label{remGaloisCorr}`, line 495):
    `normal_exists_algEquiv_of_root`, `normal_fixedField_fixingSubgroup`,
    `normal_fixedField_aut_eq_bot`, `normal_fixingSubgroup_injective`.
  - Lemma 8 (`\label{lemBinomial}`, line 549): `adjoin_rootSet_binomial_eq`,
    `binomial_splitting_field_eq`, `binomial_reducible_iff_exists_pow_eq`,
    `binomial_reducible_iff_has_root`, `binomial_irreducible_galois_cyclic`,
    `primitive_root_splitting_galois_cyclic`, `binomial_reducible_primitive_root_splitting`.
  - Lemma 9 (`\label{nagell}`, line 597; general remark, line 613) & Proposition 16
    (`\label{epstein}`, line 922): `irreducible_of_coprime_finrank`, `nagell_lemma`,
    `irreducible_of_coprime_finrank_prime`, `epstein_proposition`.
  - Lemma 10 (`\label{equal}`, line 622): `normal_irreducible_factors_same_natDegree`,
    `normal_splits_of_irreducible_prime_degree_not_irreducible`.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Simple Extensions, Tower Law, and Field Isomorphisms (Section 2.2) -/

section FieldBasics

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Simple Extension Theorem** (degree): if `α : L` is algebraic over `K`, then `[K(α) : K]`
equals `(minpoly K α).natDegree`. -/
theorem simple_extension_finrank {α : L} (hα : IsAlgebraic K α) :
    Module.finrank K K⟮α⟯ = (minpoly K α).natDegree :=
  IntermediateField.adjoin.finrank hα.isIntegral

/-- **Simple Extension Theorem** (power basis): if `α : L` is algebraic over `K`, then
`1, α, ..., α ^ (n - 1)` is a `K`-basis of `K(α)` where `n = (minpoly K α).natDegree`. -/
noncomputable def simple_extension_powerBasis {α : L} (hα : IsAlgebraic K α) :
    Module.Basis (Fin (minpoly K α).natDegree) K K⟮α⟯ :=
  (IntermediateField.adjoin.powerBasis hα.isIntegral).basis

@[simp]
lemma simple_extension_powerBasis_apply {α : L} (hα : IsAlgebraic K α)
    (i : Fin (minpoly K α).natDegree) :
    simple_extension_powerBasis hα i =
      ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ ^ (i : ℕ) :=
  (IntermediateField.adjoin.powerBasis hα.isIntegral).basis_eq_pow i

/-- **Simple Extension Theorem** (unique representation): every element `x : K(α)` can be
uniquely expressed as `∑ i : Fin n, b i • α ^ i` with `b i : K`. -/
theorem simple_extension_unique_repr {α : L} (hα : IsAlgebraic K α) (x : K⟮α⟯) :
    ∃! b : Fin (minpoly K α).natDegree → K,
      x = ∑ i : Fin (minpoly K α).natDegree,
        b i • (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ : K⟮α⟯) ^ (i : ℕ) := by
  refine ⟨fun i ↦ (simple_extension_powerBasis hα).repr x i, ?_, ?_⟩
  · calc x = ∑ i, (simple_extension_powerBasis hα).repr x i • simple_extension_powerBasis hα i :=
        ((simple_extension_powerBasis hα).sum_repr x).symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [simple_extension_powerBasis_apply]
  · intro b hb
    ext i
    have h := congr_arg (fun y ↦ (simple_extension_powerBasis hα).repr y i) hb
    simp only [map_sum, map_smul, ← simple_extension_powerBasis_apply hα, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h.symm

/-- **Tower Law**: if `L / K` and `M / L` are finite field extensions, then `M / K` is finite and
`[M : K] = [M : L] * [L : K]`. -/
theorem tower_law (M : Type*) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional L M] :
    FiniteDimensional K M ∧ Module.finrank K M = Module.finrank K L * Module.finrank L M :=
  ⟨FiniteDimensional.trans K L M, (Module.finrank_mul_finrank K L M).symm⟩

/-- **Isomorphism of simple root extensions**: if `f : K[X]` is irreducible and `α : L`, `α' : L'`
are roots of `f`, then there is a `K`-algebra isomorphism `K(α) ≃ₐ[K] K(α')` sending `α` to
`α'`. -/
theorem isomorphism_simple_root {L' : Type*} [Field L'] [Algebra K L']
    {f : K[X]} (hf : Irreducible f) {α : L} {α' : L'}
    (hα : aeval α f = 0) (hα' : aeval α' f = 0) :
    ∃ σ : K⟮α⟯ ≃ₐ[K] K⟮α'⟯,
      σ ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ =
        ⟨α', IntermediateField.mem_adjoin_simple_self K α'⟩ := by
  have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα⟩
  have hint' : IsIntegral K α' := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα'⟩
  have hmin : minpoly K α = minpoly K α' :=
    (minpoly.eq_of_irreducible hf hα).symm.trans (minpoly.eq_of_irreducible hf hα')
  have hgen : ∀ {p q : K[X]}, p = q →
      ∃ e : AdjoinRoot p ≃ₐ[K] AdjoinRoot q, e (AdjoinRoot.root p) = AdjoinRoot.root q := by
    rintro p _ rfl; exact ⟨AlgEquiv.refl, rfl⟩
  obtain ⟨e₁₂, hr₁₂⟩ := hgen hmin
  let e₁ := IntermediateField.adjoinRootEquivAdjoin K hint
  let e₂ := IntermediateField.adjoinRootEquivAdjoin K hint'
  refine ⟨e₁.symm.trans (e₁₂.trans e₂), ?_⟩
  have hr₁ : e₁ (AdjoinRoot.root (minpoly K α)) = ⟨α, mem_adjoin_simple_self K α⟩ :=
    IntermediateField.adjoinRootEquivAdjoin_apply_root K hint
  have hr₂ : e₂ (AdjoinRoot.root (minpoly K α')) = ⟨α', mem_adjoin_simple_self K α'⟩ :=
    IntermediateField.adjoinRootEquivAdjoin_apply_root K hint'
  rw [← hr₁, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hr₁₂, hr₂]

/-- **Isomorphism of splitting fields**: if `τ : K ≃+* K'` is a field isomorphism, `L` is a
splitting field of `f : K[X]`, and `L'` is a splitting field of `f.map τ : K'[X]`, then there
exists a ring isomorphism `σ : L ≃+* L'` extending `τ`. -/
theorem isomorphism_splitting_field {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (τ : K ≃+* K') (f : K[X]) [hL : f.IsSplittingField K L]
    [hL' : (f.map τ.toRingHom).IsSplittingField K' L'] :
    ∃ σ : L ≃+* L', ∀ x : K, σ (algebraMap K L x) = algebraMap K' L' (τ x) := by
  let _ : Algebra K K' := τ.toRingHom.toAlgebra
  let _ : Algebra K L' := RingHom.toAlgebra ((algebraMap K' L').comp τ.toRingHom)
  have _ : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmap_eq : (f.map τ.toRingHom).map (algebraMap K' L') = f.map (algebraMap K L') := by
    rw [Polynomial.map_map]; rfl
  have hroot : f.rootSet L' = (f.map τ.toRingHom).rootSet L' := by
    ext x
    simp only [mem_rootSet', hmap_eq]
    refine and_congr_right fun _ ↦ ?_
    change aeval x f = 0 ↔ aeval x (f.map (algebraMap K K')) = 0
    rw [aeval_map_algebraMap]
  have hL'_split : f.IsSplittingField K L' := by
    refine ⟨hmap_eq ▸ hL'.splits, eq_top_iff.mpr fun x _ ↦ ?_⟩
    let S : Subalgebra K' L' :=
      { carrier := (Algebra.adjoin K (f.rootSet L') : Set L')
        mul_mem' := fun ha hb ↦ mul_mem ha hb
        one_mem' := one_mem _
        add_mem' := fun ha hb ↦ add_mem ha hb
        zero_mem' := zero_mem _
        algebraMap_mem' := fun r' ↦ by
          obtain ⟨r, rfl⟩ := τ.surjective r'
          exact Subalgebra.algebraMap_mem (Algebra.adjoin K (f.rootSet L')) r }
    have hle : Algebra.adjoin K' ((f.map τ.toRingHom).rootSet L') ≤ S := by
      rw [Algebra.adjoin_le_iff, ← hroot]; exact Algebra.subset_adjoin
    exact hle (hL'.adjoin_rootSet ▸ trivial)
  let e : L ≃ₐ[K] L' := (Polynomial.IsSplittingField.algEquiv L f).trans
    (Polynomial.IsSplittingField.algEquiv L' f).symm
  exact ⟨e.toRingEquiv, fun x ↦ e.commutes x⟩

/-- **Transitivity on roots in normal extensions**: if `L / K` is normal and `α, α' : L` are roots
of an irreducible polynomial `f : K[X]`, then there exists `σ : L ≃ₐ[K] L` with `σ α = α'`. -/
theorem normal_exists_algEquiv_of_root [Normal K L] {f : K[X]} (hf : Irreducible f)
    {α α' : L} (hα : aeval α f = 0) (hα' : aeval α' f = 0) :
    ∃ σ : L ≃ₐ[K] L, σ α = α' := by
  obtain ⟨τ, hτ⟩ := isomorphism_simple_root hf hα hα'
  refine ⟨τ.liftNormal L, ?_⟩
  have hcomm := AlgEquiv.liftNormal_commutes τ L ⟨α, mem_adjoin_simple_self K α⟩
  rwa [hτ] at hcomm

/-- **Fixed-field recovery for intermediate fields**: in characteristic `0`, if `L / K` is normal,
then every intermediate field `M` equals the fixed field of `M.fixingSubgroup`. -/
theorem normal_fixedField_fixingSubgroup [CharZero K] [Normal K L] (M : IntermediateField K L) :
    IntermediateField.fixedField M.fixingSubgroup = M := by
  have _ : IsGalois K L := {}
  exact InfiniteGalois.fixedField_fixingSubgroup M

/-- **Fixed field of `Aut_K(L)` in characteristic `0`**: if `[CharZero K]` and `[Normal K L]`, then
the fixed field of the full automorphism group `L ≃ₐ[K] L` equals `⊥`. -/
theorem normal_fixedField_aut_eq_bot [CharZero K] [Normal K L] :
    IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
  rw [← IntermediateField.fixingSubgroup_bot]
  exact normal_fixedField_fixingSubgroup ⊥

/-- **Injectivity of fixing subgroups in normal extensions**: in characteristic `0`, if `L / K`
is normal, then `M ↦ M.fixingSubgroup` is injective on intermediate fields. -/
theorem normal_fixingSubgroup_injective [CharZero K] [Normal K L] :
    Function.Injective
      (IntermediateField.fixingSubgroup : IntermediateField K L → Subgroup (L ≃ₐ[K] L)) :=
  fun M₁ M₂ h ↦ by
    rw [← normal_fixedField_fixingSubgroup M₁, ← normal_fixedField_fixingSubgroup M₂, h]

end FieldBasics

/-! ### Splitting Fields and Galois Groups of Prime-Degree Binomials (Lemma 8) -/

section BinomialSplitting

private lemma X_pow_sub_C_ne_zero {K : Type*} [Field K] {q : ℕ} (hq : q ≠ 0) (a : K) :
    (X ^ q - C a : K[X]) ≠ 0 := fun h0 ↦ by
  have hdeg := congr_arg Polynomial.natDegree h0
  rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
  exact hq hdeg

private theorem adjoin_simple_gen_eq_top {K : Subfield ℂ} (x : ℂ) :
    IntermediateField.adjoin K
      ({(⟨x, mem_adjoin_simple_self K x⟩ : K⟮x⟯)} : Set K⟮x⟯) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let S : IntermediateField K ℂ :=
    (IntermediateField.adjoin K
      ({(⟨x, mem_adjoin_simple_self K x⟩ : K⟮x⟯)} : Set K⟮x⟯)).map K⟮x⟯.val
  have hle : K⟮x⟯ ≤ S := adjoin_simple_le_iff.mpr
    ⟨⟨x, mem_adjoin_simple_self K x⟩, mem_adjoin_simple_self K _, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle y.2
  exact Subtype.ext hzy ▸ hz

private theorem algEquiv_ext_adjoin_simple {K : Subfield ℂ} {x : ℂ} (hx : IsAlgebraic K x)
    {σ τ : K⟮x⟯ ≃ₐ[K] K⟮x⟯}
    (h : σ ⟨x, mem_adjoin_simple_self K x⟩ = τ ⟨x, mem_adjoin_simple_self K x⟩) :
    σ = τ := by
  let x' : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
  have hx' : IsAlgebraic K x' := by
    obtain ⟨p, hp0, hpx⟩ := hx
    exact ⟨p, hp0, Subtype.ext ((Polynomial.aeval_algHom_apply K⟮x⟯.val x' p).symm.trans hpx)⟩
  have htop : Algebra.adjoin K ({x'} : Set K⟮x⟯) = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hx', adjoin_simple_gen_eq_top x,
      top_toSubalgebra]
  exact AlgEquiv.coe_toAlgHom_injective
    (AlgHom.ext_of_adjoin_eq_top htop (Set.eqOn_singleton.mpr h))

/-- The subfield of `ℂ` generated over `K` by all complex roots of `X ^ q - C a` is `K(α, ε)`. -/
theorem adjoin_rootSet_binomial_eq {K : Subfield ℂ} {q : ℕ} (hq : q.Prime) {a : K} (ha : a ≠ 0)
    {α ε : ℂ} (hα : α ^ q = (a : ℂ)) (hε : IsPrimitiveRoot ε q) :
    IntermediateField.adjoin K ((X ^ q - C a : K[X]).rootSet ℂ) =
      IntermediateField.adjoin K ({α, ε} : Set ℂ) := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have hpoly0 : (X ^ q - C a : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hq.ne_zero a
  have hα0 : α ≠ 0 := fun h0 ↦ ha (Subtype.ext (by rw [← hα, h0, zero_pow hq.ne_zero]; rfl))
  have hmem_root : ∀ z : ℂ, z ∈ (X ^ q - C a : K[X]).rootSet ℂ ↔ z ^ q = (a : ℂ) := fun z ↦ by
    rw [mem_rootSet', and_iff_right (Polynomial.map_ne_zero hpoly0)]
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl
  refine le_antisymm (adjoin_le_iff.mpr fun z hz ↦ ?_) (adjoin_le_iff.mpr fun z hz ↦ ?_)
  · have hdiv : (z / α) ^ q = 1 := by
      rw [div_pow, (hmem_root z).mp hz, hα, div_self (by exact_mod_cast ha)]
    obtain ⟨r, -, hr⟩ := hε.eq_pow_of_pow_eq_one hdiv
    rw [show z = ε ^ r * α by rw [hr, div_mul_cancel₀ z hα0]]
    exact mul_mem (pow_mem (subset_adjoin K _ (by simp)) r) (subset_adjoin K _ (by simp))
  · rcases hz with h | h
    · rw [h]; exact subset_adjoin K _ ((hmem_root α).mpr hα)
    · rw [Set.mem_singleton_iff.mp h, ← mul_div_cancel_right₀ ε hα0]
      have hεα : ε * α ∈ (X ^ q - C a : K[X]).rootSet ℂ := by
        rw [hmem_root, mul_pow, hε.pow_eq_one, one_mul, hα]
      exact div_mem (subset_adjoin K _ hεα) (subset_adjoin K _ ((hmem_root α).mpr hα))

/-- **Binomial splitting field**: for a prime `q`, `a ∈ K \ {0}`, `α ^ q = a`, and a primitive
`q`-th root of unity `ε`, the extension `K(α, ε)` is a splitting field of `X ^ q - C a` over `K`.
-/
theorem binomial_splitting_field_eq {K : Subfield ℂ} {q : ℕ} (hq : q.Prime) {a : K} (ha : a ≠ 0)
    {α ε : ℂ} (hα : α ^ q = (a : ℂ)) (hε : IsPrimitiveRoot ε q) :
    (X ^ q - C a : K[X]).IsSplittingField K (IntermediateField.adjoin K ({α, ε} : Set ℂ)) := by
  let K' := IntermediateField.adjoin K ({α, ε} : Set ℂ)
  let α' : K' := ⟨α, subset_adjoin K _ (by simp)⟩
  let ε' : K' := ⟨ε, subset_adjoin K _ (by simp)⟩
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have hα' : α' ^ q = algebraMap K K' a := Subtype.ext hα
  have hε' : IsPrimitiveRoot ε' q :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K'.toSubfield).injective).mp hε
  refine ⟨?_, ?_⟩
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    exact _root_.X_pow_sub_C_splits_of_isPrimitiveRoot hε' hα'
  · have hpoly0 : (X ^ q - C a : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hq.ne_zero a
    have hα'_mem : α' ∈ (X ^ q - C a : K[X]).rootSet K' :=
      mem_rootSet'.mpr ⟨Polynomial.map_ne_zero hpoly0, by simp [hα']⟩
    have hεα'_mem : ε' * α' ∈ (X ^ q - C a : K[X]).rootSet K' :=
      mem_rootSet'.mpr ⟨Polynomial.map_ne_zero hpoly0, by simp [mul_pow, hε'.pow_eq_one, hα']⟩
    have hα'_ne : α' ≠ 0 := fun h0 ↦
      ha ((map_eq_zero_iff (algebraMap K K') (algebraMap K K').injective).mp
        (by rw [← hα', h0, zero_pow hq.ne_zero]))
    have hα'_inv : α'⁻¹ = algebraMap K K' a⁻¹ * α' ^ (q - 1) := by
      apply mul_left_cancel₀ hα'_ne
      rw [mul_inv_cancel₀ hα'_ne, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hq.pos,
        hα', ← map_mul, inv_mul_cancel₀ ha, map_one]
    have hε'_mem : ε' ∈ Algebra.adjoin K ((X ^ q - C a : K[X]).rootSet K') := by
      rw [← mul_inv_cancel_right₀ hα'_ne ε', hα'_inv]
      exact mul_mem (Algebra.subset_adjoin hεα'_mem)
        (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (Algebra.subset_adjoin hα'_mem) _))
    have hsub : Algebra.adjoin K ({α', ε'} : Set K') ≤
        Algebra.adjoin K ((X ^ q - C a : K[X]).rootSet K') :=
      Algebra.adjoin_le_iff.mpr fun z hz ↦ hz.elim (fun h ↦ h ▸ Algebra.subset_adjoin hα'_mem)
        (fun h ↦ Set.mem_singleton_iff.mp h ▸ hε'_mem)
    have halg : ∀ z ∈ ({α', ε'} : Set K'), IsAlgebraic K z := fun z hz ↦
      hz.elim (fun h ↦ h ▸ (IsIntegral.of_pow hq.pos (hα' ▸ isIntegral_algebraMap)).isAlgebraic)
        (fun h ↦ Set.mem_singleton_iff.mp h ▸
          (IsIntegral.of_pow hq.pos (hε'.pow_eq_one ▸ isIntegral_one)).isAlgebraic)
    have htop_if : IntermediateField.adjoin K ({α', ε'} : Set K') = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      let S : IntermediateField K ℂ := (IntermediateField.adjoin K ({α', ε'} : Set K')).map K'.val
      have hle : K' ≤ S := adjoin_le_iff.mpr fun z hz ↦
        hz.elim (fun h ↦ h ▸ ⟨α', subset_adjoin K _ (by simp), rfl⟩)
          (fun h ↦ Set.mem_singleton_iff.mp h ▸ ⟨ε', subset_adjoin K _ (by simp), rfl⟩)
      obtain ⟨z, hz, hzy⟩ := hle y.2
      exact Subtype.ext hzy ▸ hz
    have htop_alg : Algebra.adjoin K ({α', ε'} : Set K') = ⊤ := by
      rw [← adjoin_toSubalgebra_of_isAlgebraic halg, htop_if, top_toSubalgebra]
    exact eq_top_iff.mpr (htop_alg ▸ hsub)

/-- **Prime-degree Capelli criterion over arbitrary fields**: for a prime `q` and any `a : K`,
`X ^ q - C a` is reducible over `K` if and only if `a` is a `q`-th power in `K`. -/
theorem binomial_reducible_iff_exists_pow_eq {K : Type*} [Field K] {q : ℕ} (hq : q.Prime) (a : K) :
    ¬ Irreducible (X ^ q - C a : K[X]) ↔ ∃ b : K, b ^ q = a := by
  rw [irreducible_X_pow_sub_C_iff_of_prime hq]
  push Not
  rfl

/-- **Abel–Capelli criterion for prime-degree binomials over subfields of `ℂ`**: `X ^ q - C a` is
reducible over `K` if and only if it has a root in `K`. -/
theorem binomial_reducible_iff_has_root {K : Subfield ℂ} {q : ℕ} (hq : q.Prime) (a : K) :
    ¬ Irreducible (X ^ q - C a : K[X]) ↔ ∃ b : K, b ^ q = a :=
  binomial_reducible_iff_exists_pow_eq hq a

/-- **Kummer cyclic extension for irreducible prime-degree binomials**: if `ε ∈ K` is a
primitive `q`-th root of unity, `X ^ q - C a` is irreducible over `K`, and `α ^ q = a`, then
`K⟮α⟯` is a splitting field of `X ^ q - C a` of degree `q`, its `K`-automorphisms are uniquely
indexed by `r : Fin q` via `α ↦ ε ^ r * α`, and `Gal(K⟮α⟯/K) ≃* Multiplicative (ZMod q)`. -/
theorem binomial_irreducible_galois_cyclic {K : Subfield ℂ} {q : ℕ} (hq : q.Prime)
    {a : K} (ha : a ≠ 0) {ε : K} (hε : IsPrimitiveRoot (ε : ℂ) q)
    (hirr : Irreducible (X ^ q - C a : K[X])) {α : ℂ} (hα : α ^ q = (a : ℂ)) :
    (X ^ q - C a : K[X]).IsSplittingField K K⟮α⟯ ∧
    Module.finrank K K⟮α⟯ = q ∧
    (∀ σ : K⟮α⟯ ≃ₐ[K] K⟮α⟯, ∃ r : Fin q,
      (σ ⟨α, mem_adjoin_simple_self K α⟩ : ℂ) = (ε : ℂ) ^ (r : ℕ) * α) ∧
    (∀ r : Fin q, ∃! σ : K⟮α⟯ ≃ₐ[K] K⟮α⟯,
      (σ ⟨α, mem_adjoin_simple_self K α⟩ : ℂ) = (ε : ℂ) ^ (r : ℕ) * α) ∧
    Nonempty ((K⟮α⟯ ≃ₐ[K] K⟮α⟯) ≃* Multiplicative (ZMod q)) ∧
    IsCyclic (K⟮α⟯ ≃ₐ[K] K⟮α⟯) ∧
    Nat.card (K⟮α⟯ ≃ₐ[K] K⟮α⟯) = q := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  let α' : K⟮α⟯ := ⟨α, mem_adjoin_simple_self K α⟩
  have hα' : α' ^ q = algebraMap K K⟮α⟯ a := Subtype.ext hα
  have hεK : IsPrimitiveRoot ε q :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K).injective).mp hε
  have hgen : IntermediateField.adjoin K ({α'} : Set K⟮α⟯) = ⊤ := adjoin_simple_gen_eq_top α
  have hsplit : (X ^ q - C a : K[X]).IsSplittingField K K⟮α⟯ :=
    TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hεK hα' hgen
  have _ : Normal K K⟮α⟯ := Normal.of_isSplittingField (X ^ q - C a : K[X])
  have hα_root : aeval α (X ^ q - C a : K[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; exact hα
  have hα_alg : IsAlgebraic K α := ⟨X ^ q - C a, hirr.ne_zero, hα_root⟩
  have hfin : Module.finrank K K⟮α⟯ = q := by
    rw [adjoin.finrank hα_alg.isIntegral,
      ← minpoly.eq_of_irreducible_of_monic hirr hα_root (monic_X_pow_sub_C a hq.ne_zero),
      Polynomial.natDegree_X_pow_sub_C]
  have hα0 : α ≠ 0 := fun h0 ↦ ha (Subtype.ext (by rw [← hα, h0, zero_pow hq.ne_zero]; rfl))
  have hall : ∀ σ : K⟮α⟯ ≃ₐ[K] K⟮α⟯, ∃ r : Fin q, (σ α' : ℂ) = (ε : ℂ) ^ (r : ℕ) * α := by
    intro σ
    have hpow' : (σ α') ^ q = algebraMap K K⟮α⟯ a := by rw [← map_pow, hα', AlgEquiv.commutes]
    have hpow : (σ α' : ℂ) ^ q = (a : ℂ) := by
      have hv := congr_arg Subtype.val hpow'
      rwa [SubmonoidClass.coe_pow] at hv
    have hdiv : ((σ α' : ℂ) / α) ^ q = 1 := by
      rw [div_pow, hpow, hα, div_self (by exact_mod_cast ha)]
    obtain ⟨r, hr, heq⟩ := hε.eq_pow_of_pow_eq_one hdiv
    exact ⟨⟨r, hr⟩, by rw [heq, div_mul_cancel₀ _ hα0]⟩
  have hexuniq : ∀ r : Fin q, ∃! σ : K⟮α⟯ ≃ₐ[K] K⟮α⟯, (σ α' : ℂ) = (ε : ℂ) ^ (r : ℕ) * α := by
    intro r
    let β : K⟮α⟯ := algebraMap K K⟮α⟯ (ε ^ (r : ℕ)) * α'
    have hβ_coe : (β : ℂ) = (ε : ℂ) ^ (r : ℕ) * α := by
      change ((ε ^ (r : ℕ) : K) : ℂ) * α = _; rw [SubmonoidClass.coe_pow]
    have hα'_root : aeval α' (X ^ q - C a : K[X]) = 0 := by simp [hα']
    have hβ_root : aeval β (X ^ q - C a : K[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      dsimp only [β]
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (r : ℕ) q, pow_mul, hεK.pow_eq_one,
        one_pow, map_one, one_mul, hα']
    obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root hirr hα'_root hβ_root
    exact ⟨σ, (congr_arg Subtype.val hσ).trans hβ_coe, fun τ hτ ↦
      algEquiv_ext_adjoin_simple hα_alg (Subtype.ext (hτ.trans (hσ ▸ hβ_coe.symm)))⟩
  let ψFun : Multiplicative (ZMod q) → (K⟮α⟯ ≃ₐ[K] K⟮α⟯) := fun x ↦
    (hexuniq ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩).choose
  have hψ_spec : ∀ x : Multiplicative (ZMod q),
      (ψFun x α' : ℂ) = (ε : ℂ) ^ (Multiplicative.toAdd x).val * α := fun x ↦
    (hexuniq ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩).choose_spec.1
  let ψ : Multiplicative (ZMod q) →* (K⟮α⟯ ≃ₐ[K] K⟮α⟯) :=
    { toFun := ψFun
      map_one' := algEquiv_ext_adjoin_simple hα_alg (Subtype.ext (by rw [hψ_spec 1]; simp))
      map_mul' := fun x y ↦ algEquiv_ext_adjoin_simple hα_alg <| Subtype.ext <| by
        have hpow_mod : ∀ m : ℕ, (ε : ℂ) ^ (m % q) = (ε : ℂ) ^ m := fun m ↦ by
          conv_rhs => rw [← Nat.div_add_mod m q]
          rw [pow_add, pow_mul, hε.pow_eq_one, one_pow, one_mul]
        have hy_eq : ψFun y α' = algebraMap K K⟮α⟯ (ε ^ (Multiplicative.toAdd y).val) * α' :=
          Subtype.ext ((hψ_spec y).trans (by
            change _ = ((ε ^ (Multiplicative.toAdd y).val : K) : ℂ) * α
            rw [SubmonoidClass.coe_pow]))
        have hmul_app : ((ψFun x * ψFun y) α' : ℂ) =
            (ε : ℂ) ^ (Multiplicative.toAdd y).val * ((ψFun x) α' : ℂ) := by
          change (ψFun x (ψFun y α') : ℂ) = _
          rw [hy_eq, map_mul, AlgEquiv.commutes]
          change ((ε ^ (Multiplicative.toAdd y).val : K) : ℂ) * _ = _
          rw [SubmonoidClass.coe_pow]
        rw [hψ_spec (x * y), toAdd_mul, ZMod.val_add, hpow_mod, hmul_app, hψ_spec x,
          ← mul_assoc, ← pow_add, add_comm] }
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun x y hxy ↦ ?_, fun σ ↦ ?_⟩
    · have hval : (ε : ℂ) ^ (Multiplicative.toAdd x).val * α =
          (ε : ℂ) ^ (Multiplicative.toAdd y).val * α := by
        rw [← hψ_spec x, ← hψ_spec y]
        exact congr_arg (fun f : K⟮α⟯ ≃ₐ[K] K⟮α⟯ ↦ (f α' : ℂ)) hxy
      exact Multiplicative.toAdd.injective (ZMod.val_injective q (hε.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)))
        (mul_right_cancel₀ hα0 hval)))
    · obtain ⟨r, hr⟩ := hall σ
      refine ⟨Multiplicative.ofAdd ((r : ℕ) : ZMod q),
        algEquiv_ext_adjoin_simple hα_alg (Subtype.ext ?_)⟩
      change (ψFun (Multiplicative.ofAdd ((r : ℕ) : ZMod q)) α' : ℂ) = (σ α' : ℂ)
      rw [hψ_spec, toAdd_ofAdd, ZMod.val_natCast_of_lt r.isLt, hr]
  let e : (K⟮α⟯ ≃ₐ[K] K⟮α⟯) ≃* Multiplicative (ZMod q) := (MulEquiv.ofBijective ψ hψ_bij).symm
  have hcard : Nat.card (K⟮α⟯ ≃ₐ[K] K⟮α⟯) = q := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card q]
  exact ⟨hsplit, hfin, hall, hexuniq, ⟨e⟩,
    TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hεK hα' hgen, hcard⟩

/-- **Cyclotomic extension of prime order over a subfield of `ℂ`**: if `q` is prime and `ε : ℂ` is
a primitive `q`-th root of unity with `ε ∉ K`, then `K⟮ε⟯` is a splitting field of `X ^ q - 1`,
`[K⟮ε⟯ : K]` divides `q - 1` with `1 < [K⟮ε⟯ : K] < q`, every `K`-automorphism sends `ε ↦ ε ^ k`
with `1 ≤ k ≤ q - 1`, and `Gal(K⟮ε⟯/K)` is cyclic. -/
theorem primitive_root_splitting_galois_cyclic {K : Subfield ℂ} {q : ℕ} (hq : q.Prime)
    {ε : ℂ} (hε : IsPrimitiveRoot ε q) (hε_not : ε ∉ K) :
    (X ^ q - 1 : K[X]).IsSplittingField K K⟮ε⟯ ∧
    Module.finrank K K⟮ε⟯ ∣ q - 1 ∧
    1 < Module.finrank K K⟮ε⟯ ∧
    Module.finrank K K⟮ε⟯ < q ∧
    (∀ σ : K⟮ε⟯ ≃ₐ[K] K⟮ε⟯, ∃ k : ℕ, 1 ≤ k ∧ k ≤ q - 1 ∧
      (σ ⟨ε, mem_adjoin_simple_self K ε⟩ : ℂ) = ε ^ k) ∧
    IsCyclic (K⟮ε⟯ ≃ₐ[K] K⟮ε⟯) := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have _ : Fact q.Prime := ⟨hq⟩
  have hpair : IntermediateField.adjoin K ({(1 : ℂ), ε} : Set ℂ) = K⟮ε⟯ :=
    le_antisymm (adjoin_le_iff.mpr fun z hz ↦ hz.elim (fun h ↦ h ▸ one_mem _)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ mem_adjoin_simple_self K ε))
      (adjoin.mono K _ _ (by simp))
  have hsplit : (X ^ q - 1 : K[X]).IsSplittingField K K⟮ε⟯ := by
    have hsp := binomial_splitting_field_eq hq (one_ne_zero : (1 : K) ≠ 0)
      (by simp : (1 : ℂ) ^ q = ((1 : K) : ℂ)) hε
    rw [hpair] at hsp
    simpa only [map_one] using hsp
  have _ : FiniteDimensional K K⟮ε⟯ :=
    Polynomial.IsSplittingField.finiteDimensional K⟮ε⟯ (X ^ q - 1)
  have _ : Normal K K⟮ε⟯ := Normal.of_isSplittingField (X ^ q - 1 : K[X])
  have _ : IsGalois K K⟮ε⟯ := {}
  let ε' : K⟮ε⟯ := ⟨ε, mem_adjoin_simple_self K ε⟩
  have hε' : IsPrimitiveRoot ε' q :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K⟮ε⟯.toSubfield).injective).mp hε
  have hε_alg : IsAlgebraic K ε :=
    (IsIntegral.of_pow hq.pos (hε.pow_eq_one ▸ isIntegral_one)).isAlgebraic
  let φ : (K⟮ε⟯ ≃ₐ[K] K⟮ε⟯) →* (ZMod q)ˣ := hε'.autToPow K
  have hφ_inj : Function.Injective φ := fun σ τ hστ ↦
    algEquiv_ext_adjoin_simple hε_alg <| by
      rw [← hε'.autToPow_spec K σ, ← hε'.autToPow_spec K τ]
      exact congr_arg (fun u : (ZMod q)ˣ ↦ ε' ^ (u : ZMod q).val) hστ
  have hpow_map : ∀ σ : K⟮ε⟯ ≃ₐ[K] K⟮ε⟯, ∃ k : ℕ, 1 ≤ k ∧ k ≤ q - 1 ∧ (σ ε' : ℂ) = ε ^ k := by
    intro σ
    refine ⟨((φ σ : (ZMod q)ˣ) : ZMod q).val, ?_, ?_, ?_⟩
    · have hne : ((φ σ : (ZMod q)ˣ) : ZMod q).val ≠ 0 := fun h0 ↦
        (φ σ).ne_zero ((ZMod.val_eq_zero _).mp h0)
      omega
    · have hlt := ZMod.val_lt ((φ σ : (ZMod q)ˣ) : ZMod q); omega
    · have hspec := congr_arg Subtype.val (hε'.autToPow_spec K σ)
      exact hspec.symm.trans (SubmonoidClass.coe_pow ε' _)
  have hdvd : Module.finrank K K⟮ε⟯ ∣ q - 1 := by
    rw [← IsGalois.card_aut_eq_finrank K K⟮ε⟯, Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ h ↦ hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩)]
    have hdvd' := Subgroup.card_subgroup_dvd_card φ.range
    rwa [Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units q] at hdvd'
  have hlt : Module.finrank K K⟮ε⟯ < q := by
    have hq1 := hq.one_lt
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) hdvd; omega
  have hgt : 1 < Module.finrank K K⟮ε⟯ := by
    have hpos : 0 < Module.finrank K K⟮ε⟯ := Module.finrank_pos
    by_contra hle
    have hbot : K⟮ε⟯ = ⊥ := finrank_eq_one_iff.mp (by omega)
    obtain ⟨c, hc⟩ := mem_bot.mp (hbot ▸ mem_adjoin_simple_self K ε)
    exact hε_not (hc ▸ c.2)
  exact ⟨hsplit, hdvd, hgt, hlt, hpow_map, isCyclic_of_injective φ hφ_inj⟩

/-- **Reducible prime-degree binomial when `ε ∉ K`**: if `q` is prime, `a ∈ K \ {0}`,
`α ^ q = a`, `ε` is a primitive `q`-th root of unity with `ε ∉ K`, and `X ^ q - C a` is reducible
over `K`, then `K⟮α⟯ = K⟮ε⟯` whenever `α ∉ K`, `K⟮ε⟯` is a splitting field of both `X ^ q - C a`
and `X ^ q - 1`, `[K⟮ε⟯ : K] ∣ q - 1` with `1 < [K⟮ε⟯ : K] < q`, every `K`-automorphism maps
`ε ↦ ε ^ k` (`1 ≤ k ≤ q - 1`), and `Gal(K⟮ε⟯/K)` is cyclic. -/
theorem binomial_reducible_primitive_root_splitting {K : Subfield ℂ} {q : ℕ} (hq : q.Prime)
    {a : K} (ha : a ≠ 0) {α ε : ℂ} (hα : α ^ q = (a : ℂ)) (hε : IsPrimitiveRoot ε q)
    (hε_not : ε ∉ K) (hred : ¬ Irreducible (X ^ q - C a : K[X])) :
    (α ∉ K → K⟮α⟯ = K⟮ε⟯) ∧
    (X ^ q - C a : K[X]).IsSplittingField K K⟮ε⟯ ∧
    (X ^ q - 1 : K[X]).IsSplittingField K K⟮ε⟯ ∧
    Module.finrank K K⟮ε⟯ ∣ q - 1 ∧
    1 < Module.finrank K K⟮ε⟯ ∧
    Module.finrank K K⟮ε⟯ < q ∧
    (∀ σ : K⟮ε⟯ ≃ₐ[K] K⟮ε⟯, ∃ k : ℕ, 1 ≤ k ∧ k ≤ q - 1 ∧
      (σ ⟨ε, mem_adjoin_simple_self K ε⟩ : ℂ) = ε ^ k) ∧
    IsCyclic (K⟮ε⟯ ≃ₐ[K] K⟮ε⟯) := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨b, hb⟩ := (binomial_reducible_iff_has_root hq a).mp hred
  have hb0 : (b : ℂ) ≠ 0 := fun h0 ↦
    ha (by rw [← hb, (Subtype.ext h0 : b = 0), zero_pow hq.ne_zero])
  have hb_pow : (b : ℂ) ^ q = (a : ℂ) := by exact_mod_cast hb
  have hadj_eq : α ∉ K → K⟮α⟯ = K⟮ε⟯ := by
    intro hα_not
    let ζ : ℂ := α / (b : ℂ)
    have hζ_pow : ζ ^ q = 1 := by
      rw [div_pow, hα, hb_pow, div_self (by exact_mod_cast ha)]
    have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hα_not ((div_eq_one_iff_eq hb0).mp h1 ▸ b.2)
    have hζ_prim : IsPrimitiveRoot ζ q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hq.eq_one_or_self_of_dvd (orderOf ζ) (orderOf_dvd_of_pow_eq_one hζ_pow) with h1 | hq'
      · exact (hζ_ne1 (orderOf_eq_one_iff.mp h1)).elim
      · exact hq'
    obtain ⟨r, -, hr⟩ := hζ_prim.eq_pow_of_pow_eq_one hε.pow_eq_one
    obtain ⟨s, -, hs⟩ := hε.eq_pow_of_pow_eq_one hζ_pow
    refine le_antisymm (adjoin_simple_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)
    · rw [show α = ε ^ s * (b : ℂ) by rw [hs, div_mul_cancel₀ α hb0]]
      exact mul_mem (pow_mem (mem_adjoin_simple_self K ε) s)
        (IntermediateField.algebraMap_mem K⟮ε⟯ b)
    · rw [← hr]
      exact pow_mem (div_mem (mem_adjoin_simple_self K α)
        (IntermediateField.algebraMap_mem K⟮α⟯ b)) r
  have hpair : IntermediateField.adjoin K ({(b : ℂ), ε} : Set ℂ) = K⟮ε⟯ :=
    le_antisymm (adjoin_le_iff.mpr fun z hz ↦ hz.elim
      (fun h ↦ h ▸ IntermediateField.algebraMap_mem K⟮ε⟯ b)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ mem_adjoin_simple_self K ε))
      (adjoin.mono K _ _ (by simp))
  have hsplit_a : (X ^ q - C a : K[X]).IsSplittingField K K⟮ε⟯ := by
    have hsp := binomial_splitting_field_eq hq ha hb_pow hε
    rwa [hpair] at hsp
  obtain ⟨hsplit1, hdvd, hgt, hlt, hpow, hcyc⟩ :=
    primitive_root_splitting_galois_cyclic hq hε hε_not
  exact ⟨hadj_eq, hsplit_a, hsplit1, hdvd, hgt, hlt, hpow, hcyc⟩

end BinomialSplitting

/-! ### Nagell's Lemma, Epstein's Proposition, and Normal Factor Degrees -/

section NagellAndNormal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Coprime-degree irreducibility preservation**: if `f : K[X]` is irreducible over `K` and
`Nat.Coprime f.natDegree (Module.finrank K L)` for a finite extension `L / K`, then
`f.map (algebraMap K L)` remains irreducible over `L`. -/
theorem irreducible_of_coprime_finrank [FiniteDimensional K L] {f : K[X]} (hf : Irreducible f)
    (hcop : Nat.Coprime f.natDegree (Module.finrank K L)) :
    Irreducible (f.map (algebraMap K L)) := by
  by_contra hred
  have hdeg_pos : 0 < f.natDegree := hf.natDegree_pos
  have hmap_ne : f.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
  have hnot_unit : ¬ IsUnit (f.map (algebraMap K L)) := fun hu ↦ by
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map] at hdeg0; omega
  rw [irreducible_iff] at hred; push Not at hred
  obtain ⟨u, v, huv, hu_nu, hv_nu⟩ := hred hnot_unit
  have hu_ne : u ≠ 0 := fun h ↦ hmap_ne (by rw [huv, h, zero_mul])
  have hv_ne : v ≠ 0 := fun h ↦ hmap_ne (by rw [huv, h, mul_zero])
  have hv_pos : 0 < v.natDegree := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have hlc : v.coeff 0 ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr hv_ne; rwa [leadingCoeff, h0] at h
    exact hv_nu (Polynomial.isUnit_iff.mpr
      ⟨v.coeff 0, isUnit_iff_ne_zero.mpr hlc, (eq_C_of_natDegree_eq_zero h0).symm⟩)
  have hdeg_sum : f.natDegree = u.natDegree + v.natDegree := by
    rw [← natDegree_map (algebraMap K L), huv, natDegree_mul hu_ne hv_ne]
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu_nu hu_ne
  have _ : Fact (Irreducible g) := ⟨hg_irr⟩
  let M := AdjoinRoot g
  let α : M := AdjoinRoot.root g
  have hα_g : aeval α g = 0 := by rw [aeval_def, ← AdjoinRoot.eval₂_root g]; rfl
  have hα_fK : aeval α f = 0 := by
    rw [← aeval_map_algebraMap L, huv, map_mul]
    obtain ⟨w, rfl⟩ := hg_dvd; simp [hα_g]
  have hint_K : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα_fK⟩
  have hfin_K : Module.finrank K K⟮α⟯ = f.natDegree := by
    rw [adjoin.finrank hint_K, ← minpoly.eq_of_irreducible hf hα_fK, natDegree_mul_C]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hfin_M : Module.finrank L M = g.natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hg_irr.ne_zero), AdjoinRoot.powerBasis_dim]
  have _ : FiniteDimensional L M := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have _ : FiniteDimensional K M := FiniteDimensional.trans K L M
  have hdvd_prod : f.natDegree ∣ Module.finrank K L * g.natDegree := by
    rw [← hfin_M, Module.finrank_mul_finrank K L M, ← Module.finrank_mul_finrank K K⟮α⟯ M, hfin_K]
    exact dvd_mul_right _ _
  have hg_lt : g.natDegree < f.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hg_dvd hu_ne; omega
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hg_irr.natDegree_pos
    (hcop.dvd_of_dvd_mul_left hdvd_prod)) hg_lt

/-- **Nagell's Lemma**: if `f : K[X]` has prime degree, is irreducible over `K`, and becomes
reducible over a finite field extension `L / K`, then `f.natDegree ∣ Module.finrank K L`. -/
theorem nagell_lemma [FiniteDimensional K L] {f : K[X]} (hp : f.natDegree.Prime)
    (hf : Irreducible f) (hred : ¬ Irreducible (f.map (algebraMap K L))) :
    f.natDegree ∣ Module.finrank K L := by
  by_contra hndvd
  exact hred (irreducible_of_coprime_finrank hf (hp.coprime_iff_not_dvd.mpr hndvd))

/-- **Coprime-degree irreducibility criterion for prime degree**: if `f : K[X]` is irreducible over
`K` of prime degree and `Nat.Coprime f.natDegree (Module.finrank K L)`, then `f` remains
irreducible over `L`. -/
theorem irreducible_of_coprime_finrank_prime [FiniteDimensional K L] {f : K[X]}
    (hp : f.natDegree.Prime) (hf : Irreducible f)
    (hcop : Nat.Coprime f.natDegree (Module.finrank K L)) :
    Irreducible (f.map (algebraMap K L)) := by
  by_contra hred
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (nagell_lemma hp hf hred))

/-- **Epstein's Proposition**: an irreducible polynomial `f : K[X]` of prime degree can only
become reducible over `K(α)` for a root `α` of an irreducible polynomial `φ : K[X]` when
`f.natDegree ∣ φ.natDegree`. -/
theorem epstein_proposition {f φ : K[X]} (hp : f.natDegree.Prime) (hf : Irreducible f)
    (hφ : Irreducible φ) {α : L} (hα : aeval α φ = 0)
    (hred : ¬ Irreducible (f.map (algebraMap K K⟮α⟯))) :
    f.natDegree ∣ φ.natDegree := by
  have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨φ, hφ.ne_zero, hα⟩
  have hfin : Module.finrank K K⟮α⟯ = φ.natDegree := by
    rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible hφ hα, natDegree_mul_C]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hφ.ne_zero)
  have _ : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  rw [← hfin]
  exact nagell_lemma hp hf hred

/-- **Equal-degree factorization over normal extensions**: if `L / K` is normal and `f : K[X]` is
irreducible over `K`, then all irreducible factors of `f.map (algebraMap K L)` in `L[X]` have the
same degree. -/
theorem normal_irreducible_factors_same_natDegree [Normal K L] {f : K[X]} (hf : Irreducible f)
    {f₁ f₂ : L[X]} (hf₁ : Irreducible f₁) (hf₂ : Irreducible f₂)
    (hdvd₁ : f₁ ∣ f.map (algebraMap K L)) (hdvd₂ : f₂ ∣ f.map (algebraMap K L)) :
    f₁.natDegree = f₂.natDegree := by
  let Ω := AlgebraicClosure L
  have _ : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  have _ : Normal K Ω := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  obtain ⟨α₁, hα₁⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f₁ (fun h0 ↦
    hf₁.natDegree_pos.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
  obtain ⟨α₂, hα₂⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f₂ (fun h0 ↦
    hf₂.natDegree_pos.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
  have hα₁_f : aeval α₁ f = 0 := by
    rw [← aeval_map_algebraMap L]; obtain ⟨w, hw⟩ := hdvd₁; rw [hw, map_mul, hα₁, zero_mul]
  have hα₂_f : aeval α₂ f = 0 := by
    rw [← aeval_map_algebraMap L]; obtain ⟨w, hw⟩ := hdvd₂; rw [hw, map_mul, hα₂, zero_mul]
  obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root hf hα₁_f hα₂_f
  let τ : L ≃ₐ[K] L := σ.restrictNormal L
  have hcomm : (algebraMap L Ω).comp τ.toRingHom = σ.toRingHom.comp (algebraMap L Ω) := by
    ext x; exact σ.restrictNormal_commutes L x
  have hα₂_map : aeval α₂ (f₁.map τ.toRingHom) = 0 := by
    rw [← hσ, aeval_def, eval₂_map, hcomm]
    change eval₂ (σ.toRingHom.comp (algebraMap L Ω)) (σ.toRingHom α₁) f₁ = 0
    rw [← Polynomial.hom_eval₂]
    change σ (aeval α₁ f₁) = 0; rw [hα₁, map_zero]
  have hmap_irr : Irreducible (f₁.map τ.toRingHom) := by
    let e := Polynomial.mapEquiv τ.toRingEquiv
    change Irreducible (e f₁)
    refine ⟨fun hu ↦ hf₁.1 (by simpa using hu.map e.symm.toRingHom), fun a b hab ↦ ?_⟩
    have h' : f₁ = e.symm a * e.symm b := by
      have := congr_arg e.symm hab; simpa [map_mul] using this
    exact (hf₁.isUnit_or_isUnit h').imp (fun h ↦ by simpa using h.map e.toRingHom)
      (fun h ↦ by simpa using h.map e.toRingHom)
  have hd₁ : (f₁.map τ.toRingHom).natDegree = (minpoly L α₂).natDegree := by
    rw [← minpoly.eq_of_irreducible hmap_irr hα₂_map, natDegree_mul_C]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hmap_irr.ne_zero)
  have hd₂ : f₂.natDegree = (minpoly L α₂).natDegree := by
    rw [← minpoly.eq_of_irreducible hf₂ hα₂, natDegree_mul_C]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hf₂.ne_zero)
  have hdeg_map : (f₁.map τ.toRingHom).natDegree = f₁.natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective τ.toRingHom from τ.injective) f₁
  rw [← hdeg_map, hd₁, hd₂]

/-- **Splitting of prime-degree irreducible polynomials over normal extensions**: if `L / K` is
normal and an irreducible polynomial `f : K[X]` of prime degree becomes reducible over `L`, then
`f.map (algebraMap K L)` splits completely into linear factors over `L`. -/
theorem normal_splits_of_irreducible_prime_degree_not_irreducible [Normal K L] {f : K[X]}
    (hp : f.natDegree.Prime) (hf : Irreducible f)
    (hred : ¬ Irreducible (f.map (algebraMap K L))) :
    (f.map (algebraMap K L)).Splits := by
  let F : L[X] := f.map (algebraMap K L)
  have hF_ne : F ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
  have hF_deg : F.natDegree = f.natDegree := Polynomial.natDegree_map (algebraMap K L)
  set s : Multiset L[X] := UniqueFactorizationMonoid.factors F
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF_ne
  change s.prod * ↑u = F at hu
  have hs_irr : ∀ g ∈ s, Irreducible g := fun g hg ↦
    UniqueFactorizationMonoid.irreducible_of_factor g hg
  have hs_dvd : ∀ g ∈ s, g ∣ F := fun g hg ↦ UniqueFactorizationMonoid.dvd_of_mem_factors hg
  have hs_ne0 : (0 : L[X]) ∉ s := fun h0 ↦ (hs_irr 0 h0).ne_zero rfl
  have hs_nonempty : s ≠ 0 := fun h0 ↦ hp.ne_zero <| by
    rw [← hF_deg, ← hu, h0, Multiset.prod_zero, one_mul]
    exact Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  obtain ⟨g₀, hg₀⟩ := Multiset.exists_mem_of_ne_zero hs_nonempty
  have hall_eq : ∀ g ∈ s, g.natDegree = g₀.natDegree := fun g hg ↦
    normal_irreducible_factors_same_natDegree hf (hs_irr g hg) (hs_irr g₀ hg₀)
      (hs_dvd g hg) (hs_dvd g₀ hg₀)
  have hprod_deg : s.prod.natDegree = s.card * g₀.natDegree := by
    rw [Polynomial.natDegree_multiset_prod s hs_ne0]
    have hmap_const : s.map Polynomial.natDegree = Multiset.replicate s.card g₀.natDegree := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun d hd ↦ ?_⟩
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hd
      exact hall_eq g hg
    rw [hmap_const, Multiset.sum_replicate, smul_eq_mul]
  have hF_eq : f.natDegree = s.card * g₀.natDegree := by
    rw [← hF_deg, ← hu, natDegree_mul (Multiset.prod_ne_zero hs_ne0) u.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero, hprod_deg]
  have hg₀_deg1 : g₀.natDegree = 1 := by
    rcases hp.eq_one_or_self_of_dvd g₀.natDegree ⟨s.card, by rw [hF_eq, mul_comm]⟩ with h1 | hp_eq
    · exact h1
    · exfalso
      have hcard1 : s.card = 1 := Nat.eq_of_mul_eq_mul_right hp.pos
        (by calc s.card * f.natDegree = s.card * g₀.natDegree := by rw [hp_eq]
          _ = f.natDegree := hF_eq.symm
          _ = 1 * f.natDegree := (one_mul _).symm)
      obtain ⟨g₁, hs_eq⟩ := Multiset.card_eq_one.mp hcard1
      have hF_assoc : Associated g₁ F := ⟨u, by rw [← hu, hs_eq, Multiset.prod_singleton]⟩
      exact hred (hF_assoc.irreducible (hs_irr g₁ (by rw [hs_eq]; simp)))
  have hprod_splits : s.prod.Splits :=
    Polynomial.Splits.multisetProd fun g hg ↦
      Polynomial.Splits.of_natDegree_le_one (by rw [hall_eq g hg, hg₀_deg1])
  change F.Splits
  rw [← hu]
  exact hprod_splits.mul u.isUnit.splits

end NagellAndNormal

end Papers.arxiv_2406_14221
