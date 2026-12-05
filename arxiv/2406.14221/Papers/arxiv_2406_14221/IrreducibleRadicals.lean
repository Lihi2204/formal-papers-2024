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

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Papers.arxiv_2406_14221.ConjInvariantChain
import Papers.arxiv_2406_14221.FieldExtensions

/-!
# Solvability by Irreducible Radicals and Cyclotomic Lagrange Resolvents

This module formalizes Gauss' theorem expressing prime-order roots of unity by chains of
irreducible prime-degree radicals, the equivalence between solvability by radicals and solvability
by irreducible radicals over any characteristic-zero field, the conjugation-invariant irreducible
radical chain of Pan–Chen and Skopenkov for solvable polynomials over subfields of $\mathbb{C}$,
and the erratum and sharp repair for the cyclotomic Lagrange resolvent claim cited from Stewart
(21.9), under standard Lean axioms.

## Main declarations

- `exists_conjInvariant_irreducible_prime_radical_chain_rootOfUnity`: Gauss' theorem over any
  conjugation-invariant subfield $K \subseteq \mathbb{C}$, yielding a conjugation-invariant
  prime-degree irreducible radical chain containing a primitive $q$-th root of unity.
- `exists_irreducible_prime_radical_chain_rootOfUnity`: Gauss' theorem over any intermediate field
  of `AlgebraicClosure F` for a field `F` of characteristic `0`.
- `isPolySolvableByRadicals_iff_isPolySolvableByIrreducibleRadicals`: equivalence of
  `IsPolySolvableByRadicals f` and `IsPolySolvableByIrreducibleRadicals f` over `[CharZero F]`.
- `exists_conjInvariant_irreducible_prime_radical_chain_of_solvable`: Pan–Chen / Skopenkov
  conjugation-invariant irreducible prime-degree radical chain containing all complex roots of a
  solvable nonzero polynomial over $K \subseteq \mathbb{C}$.
- `erratum_cyclotomic_beta_not_in_previous`: disproof of the paper's prose slip asserting
  $\beta_i \in \mathbb{Z}[\varepsilon_{p-1}]$ in the inductive step for prime $p \ge 3$.
- `repair_lagrange_resolvents_cyclotomic`: sharp repair establishing existence of Lagrange
  resolvents $\beta_i$ with $\beta_i^{p-1} \in \mathbb{Z}[\varepsilon_{p-1}]$ and
  $\varepsilon_p \in \mathbb{Q}(\varepsilon_{p-1}, \beta_0, \dots, \beta_{p-2})$.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 2.2 (`lines 537–538`):
    `isPolySolvableByRadicals_iff_isPolySolvableByIrreducibleRadicals`.
  - Section 4 (`line 1015`): `exists_conjInvariant_irreducible_prime_radical_chain_rootOfUnity`,
    `exists_irreducible_prime_radical_chain_rootOfUnity`.
  - Section 4 (`lines 1022–1025`):
    `exists_conjInvariant_irreducible_prime_radical_chain_of_solvable`.
  - Section 4 (`lines 1026–1031`, citing Stewart (21.9)):
    `erratum_cyclotomic_beta_not_in_previous`, `repair_lagrange_resolvents_cyclotomic`.

## Formalization notes

- Section 4 (`lines 1026–1031`): the prose writes $\beta_i \in \mathbb{Z}[\varepsilon_{p-1}]$
  instead of $\beta_i^{p-1} \in \mathbb{Z}[\varepsilon_{p-1}]$; see
  `erratum_cyclotomic_beta_not_in_previous` and `repair_lagrange_resolvents_cyclotomic`.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Generic chain utilities -/

private def PredChain {α : Type*} (P : α → α → Prop) {t : ℕ} (K L : α)
    (M : Fin (t + 1) → α) : Prop :=
  M 0 = K ∧ M (Fin.last t) = L ∧ ∀ i : Fin t, P (M i.castSucc) (M i.succ)

private lemma predChain_refl {α : Type*} (P : α → α → Prop) (K : α) :
    PredChain P K K (fun _ : Fin 1 ↦ K) :=
  ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩

private lemma predChain_snoc {α : Type*} {P : α → α → Prop} {t : ℕ} {K N L : α}
    {M : Fin (t + 1) → α} (hM : PredChain P K N M) (hNL : P N L) :
    PredChain P K L (Fin.snoc M L) := by
  refine ⟨by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hM.1, Fin.snoc_last _ _,
    fun i ↦ ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hM.2.2 j
  · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hM.2.1] using hNL

private lemma predChain_trans {α : Type*} {P : α → α → Prop} {t₁ t₂ : ℕ} {K N L : α}
    {M₁ : Fin (t₁ + 1) → α} {M₂ : Fin (t₂ + 1) → α}
    (h₁ : PredChain P K N M₁) (h₂ : PredChain P N L M₂) :
    ∃ (t : ℕ) (M : Fin (t + 1) → α), PredChain P K L M := by
  induction t₂ generalizing L with
  | zero =>
    have hNL : N = L := by
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [← h₂.1, ← h0, h₂.2.1]
    exact ⟨t₁, M₁, hNL ▸ h₁⟩
  | succ t₂ ih =>
    let M₂' : Fin (t₂ + 1) → α := fun j ↦ M₂ j.castSucc
    have hM₂' : PredChain P N (M₂ (Fin.last t₂).castSucc) M₂' :=
      ⟨h₂.1, rfl, fun j ↦ h₂.2.2 j.castSucc⟩
    obtain ⟨t, M, hM⟩ := ih hM₂'
    have hlast_step : P (M₂ (Fin.last t₂).castSucc) L := by
      have hlast_eq : (Fin.last t₂).succ = Fin.last (t₂ + 1) := rfl
      simpa only [hlast_eq, h₂.2.1] using h₂.2.2 (Fin.last t₂)
    exact ⟨t + 1, Fin.snoc M L, predChain_snoc hM hlast_step⟩

private lemma predChain_le {α : Type*} [Preorder α] {P : α → α → Prop}
    (hP : ∀ {A B : α}, P A B → A ≤ B) {t : ℕ} {K L : α} {M : Fin (t + 1) → α}
    (h : PredChain P K L M) : K ≤ L := by
  have hmono : Monotone M := Fin.monotone_iff_le_succ.mpr fun i ↦ hP (h.2.2 i)
  rw [← h.1, ← h.2.1]
  exact hmono (Fin.zero_le (Fin.last t))

/-! ### Cyclic Galois–Kummer descent step for prime-order roots of unity -/

private lemma adjoin_simple_gen_eq_top {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (x : Ω) :
    IntermediateField.adjoin K
      ({(⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ :
        IntermediateField.adjoin K ({x} : Set Ω))} :
        Set (IntermediateField.adjoin K ({x} : Set Ω))) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let L := IntermediateField.adjoin K ({x} : Set Ω)
  let S : IntermediateField K Ω :=
    (IntermediateField.adjoin K
      ({(⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : L)} : Set L)).map L.val
  have hle : L ≤ S := IntermediateField.adjoin_simple_le_iff.mpr
    ⟨⟨x, IntermediateField.mem_adjoin_simple_self K x⟩,
      IntermediateField.mem_adjoin_simple_self K _, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle y.2
  exact Subtype.ext hzy ▸ hz

private lemma cyclotomic_simple_isGalois_isCyclic {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : Subfield Ω) {q : ℕ} (hq : q.Prime) {ζ : Ω} (hζ : IsPrimitiveRoot ζ q) :
    let L := IntermediateField.adjoin K ({ζ} : Set Ω)
    IsGalois K L ∧ FiniteDimensional K L ∧ IsCyclic (L ≃ₐ[K] L) ∧
      Module.finrank K L ∣ q - 1 ∧ (ζ ∉ K → 1 < Module.finrank K L) := by
  intro L
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have _ : Fact q.Prime := ⟨hq⟩
  let ζ' : L := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  have hζ' : IsPrimitiveRoot ζ' q :=
    (IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp hζ
  have hζ'_int : IsIntegral K ζ' :=
    IsIntegral.of_pow hq.pos (hζ'.pow_eq_one ▸ isIntegral_one)
  have hgen_alg : Algebra.adjoin K ({ζ'} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ'_int.isAlgebraic,
      adjoin_simple_gen_eq_top ζ, IntermediateField.top_toSubalgebra]
  have hsplit : (X ^ q - 1 : K[X]).IsSplittingField K L := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      have h1 : (1 : L) ^ q = algebraMap K L 1 := by simp
      simpa only [map_one] using _root_.X_pow_sub_C_splits_of_isPrimitiveRoot hζ' h1
    · have hmem : ζ' ∈ (X ^ q - 1 : K[X]).rootSet L := by
        refine mem_rootSet'.mpr ⟨Polynomial.map_ne_zero ?_, ?_⟩
        · intro h0
          have hd := congr_arg Polynomial.natDegree h0
          rw [show (1 : K[X]) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C,
            Polynomial.natDegree_zero] at hd
          exact hq.ne_zero hd
        · simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
          exact hζ'.pow_eq_one
      exact eq_top_iff.mpr (hgen_alg ▸ Algebra.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin hmem)))
  have _ : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L (X ^ q - 1)
  have _ : Normal K L := Normal.of_isSplittingField (X ^ q - 1 : K[X])
  have _ : IsGalois K L := {}
  let φ : (L ≃ₐ[K] L) →* (ZMod q)ˣ := hζ'.autToPow K
  have hφ_inj : Function.Injective φ := fun σ τ hστ ↦ by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hgen_alg
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change σ ζ' = τ ζ'
    rw [← hζ'.autToPow_spec K σ, ← hζ'.autToPow_spec K τ]
    exact congr_arg (fun u : (ZMod q)ˣ ↦ ζ' ^ (u : ZMod q).val) hστ
  have hdvd : Module.finrank K L ∣ q - 1 := by
    rw [← IsGalois.card_aut_eq_finrank K L,
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun _ _ h ↦ hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩)]
    have hdvd' := Subgroup.card_subgroup_dvd_card φ.range
    rwa [Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units q] at hdvd'
  refine ⟨inferInstance, inferInstance, isCyclic_of_injective φ hφ_inj, hdvd, fun hζ_not ↦ ?_⟩
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  by_contra hle
  have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp (by omega)
  have hmem_bot : ζ ∈ (⊥ : IntermediateField K Ω) :=
    hbot ▸ IntermediateField.mem_adjoin_simple_self K ζ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_bot
  exact hζ_not (hc ▸ c.2)

private lemma mul_comm_of_isCyclic' {G : Type*} [Group G] [IsCyclic G] (x y : G) :
    x * y = y * x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [← zpow_add, add_comm, zpow_add]

private lemma cyclic_kummer_descent_step {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : Subfield Ω) {q : ℕ} (hq : q.Prime) {ζ : Ω} (hζ : IsPrimitiveRoot ζ q)
    (hζ_not : ζ ∉ K)
    (hprim : ∀ r : ℕ, r.Prime →
      r ∣ Module.finrank K (IntermediateField.adjoin K ({ζ} : Set Ω)) →
      ∃ ξ : Ω, ξ ∈ K ∧ IsPrimitiveRoot ξ r)
    (τ : Ω ≃+* Ω) (hτK : ∀ z : Ω, τ z ∈ K ↔ z ∈ K)
    (hτL : ∀ z : Ω, τ z ∈ IntermediateField.adjoin K ({ζ} : Set Ω) ↔
      z ∈ IntermediateField.adjoin K ({ζ} : Set Ω)) :
    ∃ (r : ℕ) (γ : Ω) (c : K),
      r.Prime ∧ r ∣ Module.finrank K (IntermediateField.adjoin K ({ζ} : Set Ω)) ∧
      γ ^ r = (c : Ω) ∧ Irreducible (X ^ r - C c : K[X]) ∧
      (∀ z : Ω, z ∈ IntermediateField.adjoin K ({γ} : Set Ω) →
        τ z ∈ IntermediateField.adjoin K ({γ} : Set Ω)) ∧
      (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield ≤
        (IntermediateField.adjoin K ({ζ} : Set Ω)).toSubfield ∧
      Subfield.relfinrank K (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield = r := by
  classical
  let L := IntermediateField.adjoin K ({ζ} : Set Ω)
  obtain ⟨_, _, hcyc, -, hgt⟩ := cyclotomic_simple_isGalois_isCyclic K hq hζ
  let d : ℕ := Module.finrank K L
  have hd_gt : 1 < d := hgt hζ_not
  let r : ℕ := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ d := Nat.minFac_dvd d
  obtain ⟨ξ, hξK, hξ⟩ := hprim r hr hr_dvd
  have hξ' : IsPrimitiveRoot (⟨ξ, hξK⟩ : K) r :=
    (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K).injective).mp hξ
  have hcard_gal : Nat.card (L ≃ₐ[K] L) = d := IsGalois.card_aut_eq_finrank K L
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (L ≃ₐ[K] L))
  have hg_ord : orderOf g = d := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard_gal
  let H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers (g ^ r)
  have hm_pos : 0 < d / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr.pos
  have hH_card : Nat.card H = d / r := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hr.ne_zero (hg_ord ▸ hr_dvd), hg_ord]
  let M₀ : IntermediateField K L := IntermediateField.fixedField H
  have hKM₀ : Module.finrank K M₀ = r := by
    have hmul := Module.finrank_mul_finrank K M₀ L
    rw [IntermediateField.finrank_fixedField_eq_card H, hH_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right hm_pos (hmul.trans (Nat.mul_div_cancel' hr_dvd).symm)
  have _ : H.Normal := ⟨fun n hn σ ↦ by rwa [mul_comm_of_isCyclic' σ n, mul_inv_cancel_right]⟩
  have _ : FiniteDimensional K M₀ := FiniteDimensional.left K M₀ L
  have _ : IsGalois K M₀ := IsGalois.of_fixedField_normal_subgroup H
  let ψ : (L ≃ₐ[K] L) →* (M₀ ≃ₐ[K] M₀) :=
    (IsGalois.normalAutEquivQuotient H).toMonoidHom.comp (QuotientGroup.mk' H)
  have _ : IsCyclic (M₀ ≃ₐ[K] M₀) := isCyclic_of_surjective ψ
    ((IsGalois.normalAutEquivQuotient H).surjective.comp (QuotientGroup.mk'_surjective H))
  have hK_prim : (primitiveRoots (Module.finrank K M₀) K).Nonempty := by
    rw [hKM₀]
    exact ⟨⟨ξ, hξK⟩, (mem_primitiveRoots hr.pos).mpr hξ'⟩
  obtain ⟨γ₀, ⟨c, hc⟩, hγ₀_top⟩ := exists_root_adjoin_eq_top_of_isCyclic K M₀ hK_prim
  have hirr : Irreducible (X ^ r - C c : K[X]) := by
    rw [← hKM₀]
    exact irreducible_X_pow_sub_C_of_root_adjoin_eq_top hc.symm hγ₀_top
  let f : M₀ →ₐ[K] Ω := IsScalarTower.toAlgHom K M₀ Ω
  let γ : Ω := f γ₀
  have hγ_pow : γ ^ r = (c : Ω) := by
    have hc' : γ₀ ^ r = algebraMap K M₀ c := by simpa [hKM₀] using hc.symm
    calc γ ^ r = f (γ₀ ^ r) := (map_pow f γ₀ r).symm
      _ = f (algebraMap K M₀ c) := by rw [hc']
      _ = (c : Ω) := f.commutes c
  have hM₀_map : IntermediateField.adjoin K ({γ} : Set Ω) =
      (⊤ : IntermediateField K M₀).map f := by
    rw [← hγ₀_top, IntermediateField.adjoin_map, Set.image_singleton]
  have hle_L : (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield ≤ L.toSubfield := by
    rw [hM₀_map]
    rintro _ ⟨y, -, rfl⟩
    exact (y : L).2
  have hrel : Subfield.relfinrank K (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield = r := by
    have hK_le : K ≤ (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield := fun z hz ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({γ} : Set Ω)) ⟨z, hz⟩
    rw [Subfield.relfinrank_eq_finrank_of_le hK_le]
    have hext : Subfield.extendScalars hK_le = IntermediateField.adjoin K ({γ} : Set Ω) :=
      IntermediateField.toSubfield_inj.mp rfl
    rw [hext]
    let e : M₀ ≃ₐ[K] IntermediateField.adjoin K ({γ} : Set Ω) :=
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivMap ⊤ f)).trans
        (IntermediateField.equivOfEq hM₀_map.symm)
    exact e.toLinearEquiv.finrank_eq.symm.trans hKM₀
  have hτ_symm_K : ∀ z : Ω, τ.symm z ∈ K ↔ z ∈ K := fun z ↦ by
    simpa using (hτK (τ.symm z)).symm
  have hτ_symm_L : ∀ z : Ω, τ.symm z ∈ L ↔ z ∈ L := fun z ↦ by
    simpa using (hτL (τ.symm z)).symm
  let τL : L ≃+* L :=
    { toFun := fun x ↦ ⟨τ x, (hτL x).mpr x.2⟩
      invFun := fun x ↦ ⟨τ.symm x, (hτ_symm_L x).mpr x.2⟩
      left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (τ.apply_symm_apply x)
      map_mul' := fun x y ↦ Subtype.ext (map_mul τ (x : Ω) (y : Ω))
      map_add' := fun x y ↦ Subtype.ext (map_add τ (x : Ω) (y : Ω)) }
  let cτ : (L ≃ₐ[K] L) ≃* (L ≃ₐ[K] L) :=
    { toFun := fun σ ↦
        { toRingEquiv := τL.symm.trans (σ.toRingEquiv.trans τL)
          commutes' := fun k ↦ Subtype.ext <| by
            have hk : τL.symm (algebraMap K L k) =
                algebraMap K L ⟨τ.symm (k : Ω), (hτ_symm_K (k : Ω)).mpr k.2⟩ := rfl
            change (τL (σ (τL.symm (algebraMap K L k))) : Ω) = (k : Ω)
            rw [hk, AlgEquiv.commutes]
            exact τ.apply_symm_apply (k : Ω) }
      invFun := fun σ ↦
        { toRingEquiv := τL.trans (σ.toRingEquiv.trans τL.symm)
          commutes' := fun k ↦ Subtype.ext <| by
            have hk : τL (algebraMap K L k) =
                algebraMap K L ⟨τ (k : Ω), (hτK (k : Ω)).mpr k.2⟩ := rfl
            change (τL.symm (σ (τL (algebraMap K L k))) : Ω) = (k : Ω)
            rw [hk, AlgEquiv.commutes]
            exact τ.symm_apply_apply (k : Ω) }
      left_inv := fun σ ↦ by ext x; exact congr_arg Subtype.val (by simp)
      right_inv := fun σ ↦ by ext x; exact congr_arg Subtype.val (by simp)
      map_mul' := fun σ₁ σ₂ ↦ by ext x; exact congr_arg Subtype.val (by simp) }
  let H' : Subgroup (L ≃ₐ[K] L) := H.map cτ.toMonoidHom
  have hH'_card : Nat.card H' = d / r := by
    rw [← hH_card]
    exact Nat.card_congr (H.equivMapOfInjective cτ.toMonoidHom cτ.injective).toEquiv.symm
  have hH'_eq : H' = H := by
    have hle : H' ≤ H := by
      change (Subgroup.zpowers (g ^ r)).map cτ.toMonoidHom ≤ H
      rw [MonoidHom.map_zpowers cτ.toMonoidHom (g ^ r), Subgroup.zpowers_le]
      obtain ⟨k, hk⟩ := hg (cτ g)
      refine ⟨k, ?_⟩
      change (g ^ r) ^ k = cτ (g ^ r)
      rw [map_pow, ← hk, ← zpow_natCast g r, ← zpow_mul, mul_comm (r : ℤ) k, zpow_mul,
        zpow_natCast]
    have _ : Finite H := Nat.finite_of_card_ne_zero (by rw [hH_card]; omega)
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hH'_card, hH_card])
  have hτ_gamma : ∀ z : Ω, z ∈ IntermediateField.adjoin K ({γ} : Set Ω) →
      τ z ∈ IntermediateField.adjoin K ({γ} : Set Ω) := by
    intro z hz
    rw [hM₀_map] at hz ⊢
    obtain ⟨y, -, rfl⟩ := hz
    have hτy_M₀ : τL (y : L) ∈ M₀ := by
      change τL (y : L) ∈ IntermediateField.fixedField H
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hσ_mem : cτ.symm σ ∈ H := by
        rw [← hH'_eq] at hσ
        obtain ⟨σ₀, hσ₀, hEq⟩ := hσ
        simpa [← hEq] using hσ₀
      have hfix : τL.symm (σ (τL (y : L))) = (y : L) :=
        (IntermediateField.mem_fixedField_iff (H := H) (y : L)).mp y.2 (cτ.symm σ) hσ_mem
      simpa only [RingEquiv.apply_symm_apply] using congr_arg τL hfix
    exact ⟨⟨τL (y : L), hτy_M₀⟩, trivial, rfl⟩
  exact ⟨r, γ, c, hr, hr_dvd, hγ_pow, hirr, hτ_gamma, hle_L, hrel⟩

/-! ### Parametric Gauss theorem on roots of unity -/

private def InvIrredSubfieldStep {Ω : Type*} [Field Ω] (Inv : Subfield Ω → Prop)
    (A B : Subfield Ω) : Prop :=
  Inv A ∧ Inv B ∧ ∃ (α : Ω) (r : ℕ), r.Prime ∧ α ^ r ∈ A ∧
    B = (IntermediateField.adjoin A ({α} : Set Ω)).toSubfield ∧
    IsIrreducibleRadical A α r

private lemma invIrredSubfieldStep_le {Ω : Type*} [Field Ω] {Inv : Subfield Ω → Prop}
    {A B : Subfield Ω} (h : InvIrredSubfieldStep Inv A B) : A ≤ B := by
  obtain ⟨-, -, α, r, -, -, rfl, -⟩ := h
  intro z hz
  exact IntermediateField.algebraMap_mem (IntermediateField.adjoin A ({α} : Set Ω)) ⟨z, hz⟩

private lemma exists_subfield_irred_of_finset {Ω : Type*} [Field Ω]
    (Inv : Subfield Ω → Prop)
    (hexists_prim : ∀ r : ℕ, r.Prime → ∃ ξ : Ω, IsPrimitiveRoot ξ r) {q : ℕ}
    (ih : ∀ r : ℕ, r < q → r.Prime → ∀ {K : Subfield Ω}, Inv K →
      ∀ {ξ : Ω}, IsPrimitiveRoot ξ r →
      ∃ (t : ℕ) (L : Subfield Ω) (M : Fin (t + 1) → Subfield Ω),
        PredChain (InvIrredSubfieldStep Inv) K L M ∧ Inv L ∧ ξ ∈ L)
    (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime ∧ r < q) {K : Subfield Ω} (hK : Inv K) :
    ∃ (t : ℕ) (K₁ : Subfield Ω) (M : Fin (t + 1) → Subfield Ω),
      PredChain (InvIrredSubfieldStep Inv) K K₁ M ∧ Inv K₁ ∧
      ∀ r ∈ T, ∃ ξ : Ω, ξ ∈ K₁ ∧ IsPrimitiveRoot ξ r := by
  induction T using Finset.induction with
  | empty =>
    exact ⟨0, K, fun _ ↦ K, predChain_refl _ K, hK, fun _ hr ↦ (Finset.notMem_empty _ hr).elim⟩
  | @insert r T hr_not ihT =>
    obtain ⟨t₁, K', M₁, hM₁, hK', hprim₁⟩ :=
      ihT (fun r' hr' ↦ hT r' (Finset.mem_insert_of_mem hr'))
    have ⟨hr_prime, hr_lt⟩ := hT r (Finset.mem_insert_self r T)
    obtain ⟨ξ₀, hξ₀⟩ := hexists_prim r hr_prime
    obtain ⟨t₂, K₁, M₂, hM₂, hK₁, hξ₀_mem⟩ := ih r hr_lt hr_prime hK' hξ₀
    obtain ⟨t, M, hM⟩ := predChain_trans hM₁ hM₂
    have hK'_le_K₁ : K' ≤ K₁ := predChain_le invIrredSubfieldStep_le hM₂
    refine ⟨t, K₁, M, hM, hK₁, fun r' hr' ↦ ?_⟩
    rcases Finset.mem_insert.mp hr' with rfl | hr'_T
    · exact ⟨ξ₀, hξ₀_mem, hξ₀⟩
    · obtain ⟨ξ, hξK', hξ⟩ := hprim₁ r' hr'_T
      exact ⟨ξ, hK'_le_K₁ hξK', hξ⟩

private lemma exists_subfield_irred_rootOfUnity_inner {Ω : Type*} [Field Ω] [CharZero Ω]
    (Inv : Subfield Ω → Prop) (τ : Ω ≃+* Ω)
    (hτ_inv : ∀ K : Subfield Ω, Inv K → ∀ z : Ω, τ z ∈ K ↔ z ∈ K)
    (hInv_adjoin_root : ∀ {K : Subfield Ω} {q : ℕ} {ζ : Ω},
      Inv K → q.Prime → IsPrimitiveRoot ζ q →
      Inv (IntermediateField.adjoin K ({ζ} : Set Ω)).toSubfield)
    (hInv_step : ∀ {K : Subfield Ω} {γ : Ω},
      Inv K → K ≤ (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield →
      (∀ z : Ω, z ∈ IntermediateField.adjoin K ({γ} : Set Ω) →
        τ z ∈ IntermediateField.adjoin K ({γ} : Set Ω)) →
      Inv (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield)
    {q : ℕ} (hq : q.Prime) {ζ : Ω} (hζ : IsPrimitiveRoot ζ q) :
    ∀ (d : ℕ) {K : Subfield Ω}, Inv K →
      (∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ ξ : Ω, ξ ∈ K ∧ IsPrimitiveRoot ξ r) →
      Module.finrank K (IntermediateField.adjoin K ({ζ} : Set Ω)) = d →
      ∃ (t : ℕ) (L : Subfield Ω) (M : Fin (t + 1) → Subfield Ω),
        PredChain (InvIrredSubfieldStep Inv) K L M ∧ Inv L ∧ ζ ∈ L := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro K hK hprim hd
    by_cases hζK : ζ ∈ K
    · exact ⟨0, K, fun _ ↦ K, predChain_refl _ K, hK, hζK⟩
    · have hfin_dvd : Module.finrank K (IntermediateField.adjoin K ({ζ} : Set Ω)) ∣ q - 1 :=
        (cyclotomic_simple_isGalois_isCyclic K hq hζ).2.2.2.1
      have hgt : 1 < d := hd ▸ (cyclotomic_simple_isGalois_isCyclic K hq hζ).2.2.2.2 hζK
      obtain ⟨r, γ, c, hr, hr_dvd, hγ_pow, hirr, hτγ, hM₀_le_L, hrel⟩ :=
        cyclic_kummer_descent_step K hq hζ hζK
          (fun r hr hr_d ↦ hprim r hr (dvd_trans hr_d hfin_dvd)) τ (hτ_inv K hK)
          (hτ_inv _ (hInv_adjoin_root hK hq hζ))
      let M₀ : Subfield Ω := (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield
      have hK_le_M₀ : K ≤ M₀ := fun z hz ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({γ} : Set Ω)) ⟨z, hz⟩
      have hM₀_inv : Inv M₀ := hInv_step hK hK_le_M₀ hτγ
      let L_K := (IntermediateField.adjoin K ({ζ} : Set Ω)).toSubfield
      let L_M := (IntermediateField.adjoin M₀ ({ζ} : Set Ω)).toSubfield
      have hL_eq : L_M = L_K := le_antisymm
        (by
          rw [show L_M = (IntermediateField.adjoin M₀ ({ζ} : Set Ω)).toSubfield from rfl,
            IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          exact Set.union_subset (fun _ ⟨x, hx⟩ ↦ hx ▸ hM₀_le_L x.2)
            (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K ζ)))
        (by
          rw [show L_K = (IntermediateField.adjoin K ({ζ} : Set Ω)).toSubfield from rfl,
            IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          exact Set.union_subset
            (fun _ ⟨x, hx⟩ ↦ hx ▸ IntermediateField.algebraMap_mem
              (IntermediateField.adjoin M₀ ({ζ} : Set Ω)) ⟨x, hK_le_M₀ x.2⟩)
            (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self M₀ ζ)))
      have hmul_rel := Subfield.relfinrank_mul_relfinrank hK_le_M₀ hM₀_le_L
      have hM₀_le_LM : M₀ ≤ L_M := fun z hz ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin M₀ ({ζ} : Set Ω)) ⟨z, hz⟩
      have hK_le_LK : K ≤ L_K := fun z hz ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({ζ} : Set Ω)) ⟨z, hz⟩
      have hr1 : Subfield.relfinrank M₀ L_K =
          Module.finrank M₀ (IntermediateField.adjoin M₀ ({ζ} : Set Ω)) := by
        rw [← hL_eq, Subfield.relfinrank_eq_finrank_of_le hM₀_le_LM]
        exact congr_arg (fun E : IntermediateField (↥M₀) Ω ↦ Module.finrank M₀ E)
          (IntermediateField.toSubfield_inj.mp rfl)
      have hr2 : Subfield.relfinrank K L_K = d := by
        rw [Subfield.relfinrank_eq_finrank_of_le hK_le_LK]
        exact (congr_arg (fun E : IntermediateField (↥K) Ω ↦ Module.finrank K E)
          (IntermediateField.toSubfield_inj.mp rfl)).trans hd
      rw [hrel, hr1, hr2] at hmul_rel
      have hd'_eq : Module.finrank M₀ (IntermediateField.adjoin M₀ ({ζ} : Set Ω)) = d / r :=
        Nat.eq_of_mul_eq_mul_left hr.pos
          (hmul_rel.trans (Nat.mul_div_cancel' (hd ▸ hr_dvd)).symm)
      obtain ⟨t', L', M', hM', hL', hζ_mem⟩ := ih (d / r) (Nat.div_lt_self (by omega) hr.one_lt)
        hM₀_inv (fun r' hr' hd' ↦ let ⟨ξ, hξK, hξ⟩ := hprim r' hr' hd'; ⟨ξ, hK_le_M₀ hξK, hξ⟩)
        hd'_eq
      have hstep : InvIrredSubfieldStep Inv K M₀ :=
        ⟨hK, hM₀_inv, γ, r, hr, hγ_pow ▸ c.2, rfl,
          isIrreducibleRadical_iff.mpr ⟨hr.pos, c, hγ_pow, hirr⟩⟩
      obtain ⟨t, M, hM⟩ := predChain_trans
        (predChain_snoc (predChain_refl (InvIrredSubfieldStep Inv) K) hstep) hM'
      exact ⟨t, L', M, hM, hL', hζ_mem⟩

private lemma exists_subfield_irred_rootOfUnity_chain {Ω : Type*} [Field Ω] [CharZero Ω]
    (Inv : Subfield Ω → Prop) (τ : Ω ≃+* Ω)
    (hτ_inv : ∀ K : Subfield Ω, Inv K → ∀ z : Ω, τ z ∈ K ↔ z ∈ K)
    (hInv_adjoin_root : ∀ {K : Subfield Ω} {q : ℕ} {ζ : Ω},
      Inv K → q.Prime → IsPrimitiveRoot ζ q →
      Inv (IntermediateField.adjoin K ({ζ} : Set Ω)).toSubfield)
    (hInv_step : ∀ {K : Subfield Ω} {γ : Ω},
      Inv K → K ≤ (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield →
      (∀ z : Ω, z ∈ IntermediateField.adjoin K ({γ} : Set Ω) →
        τ z ∈ IntermediateField.adjoin K ({γ} : Set Ω)) →
      Inv (IntermediateField.adjoin K ({γ} : Set Ω)).toSubfield)
    (hexists_prim : ∀ r : ℕ, r.Prime → ∃ ξ : Ω, IsPrimitiveRoot ξ r)
    {q : ℕ} (hq : q.Prime) {K : Subfield Ω} (hK : Inv K)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ q) :
    ∃ (t : ℕ) (L : Subfield Ω) (M : Fin (t + 1) → Subfield Ω),
      PredChain (InvIrredSubfieldStep Inv) K L M ∧ Inv L ∧ ζ ∈ L := by
  revert hq
  induction q using Nat.strongRecOn generalizing K ζ with
  | ind q ih =>
    intro hq
    by_cases hζK : ζ ∈ K
    · exact ⟨0, K, fun _ ↦ K, predChain_refl _ K, hK, hζK⟩
    · have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
      have hT : ∀ r ∈ (q - 1).primeFactors, r.Prime ∧ r < q := fun r hr ↦
        ⟨Nat.prime_of_mem_primeFactors hr,
          by have := Nat.le_of_dvd hq1_pos (Nat.dvd_of_mem_primeFactors hr); omega⟩
      obtain ⟨t₁, K₁, M₁, hM₁, hK₁, hprim₁⟩ :=
        exists_subfield_irred_of_finset Inv hexists_prim
          (fun r hr hr_p {_} hK' {_} hξ ↦ ih r hr hK' hξ hr_p) (q - 1).primeFactors hT hK
      have hK₁_prim : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
          ∃ ξ : Ω, ξ ∈ K₁ ∧ IsPrimitiveRoot ξ r := fun r hr hr_dvd ↦
        hprim₁ r (Nat.mem_primeFactors.mpr ⟨hr, hr_dvd, hq1_pos.ne'⟩)
      obtain ⟨t₂, L, M₂, hM₂, hL, hζL⟩ :=
        exists_subfield_irred_rootOfUnity_inner Inv τ hτ_inv hInv_adjoin_root hInv_step hq hζ
          (Module.finrank K₁ (IntermediateField.adjoin K₁ ({ζ} : Set Ω))) hK₁ hK₁_prim rfl
      obtain ⟨t, M, hM⟩ := predChain_trans hM₁ hM₂
      exact ⟨t, L, M, hM, hL, hζL⟩

/-! ### Gauss' theorem on roots of unity and solvability by irreducible radicals -/

/-- **Gauss' theorem on roots of unity by irreducible radicals**: for any
conjugation-invariant subfield `K : Subfield ℂ`, prime `q`, and primitive `q`-th root of unity
`ζ : ℂ`, there exists a conjugation-invariant prime-degree radical chain `K = M 0 ≤ ... ≤ M t = L`
with `ζ ∈ L` whose every step adjoins an irreducible prime-degree radical. -/
theorem exists_conjInvariant_irreducible_prime_radical_chain_rootOfUnity
    {K : Subfield ℂ} (hK : IsConjInvariant K) {q : ℕ} (hq : q.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    ∃ (t : ℕ) (L : Subfield ℂ) (M : Fin (t + 1) → Subfield ℂ),
      IsConjInvariantPrimeRadicalChain K L M ∧ ζ ∈ L ∧
      ∀ i : Fin t, ∃ (α : ℂ) (r : ℕ),
        r.Prime ∧ α ^ r ∈ M i.castSucc ∧
        M i.succ = (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)).toSubfield ∧
        IsIrreducibleRadical (M i.castSucc) α r := by
  let τ : ℂ ≃+* ℂ :=
    { toFun := starRingEnd ℂ, invFun := starRingEnd ℂ, left_inv := star_star,
      right_inv := star_star, map_mul' := map_mul (starRingEnd ℂ),
      map_add' := map_add (starRingEnd ℂ) }
  obtain ⟨t, L, M, hM, hL, hζL⟩ := exists_subfield_irred_rootOfUnity_chain IsConjInvariant τ
    (fun K hK z ↦ ⟨fun hz ↦ by
      simpa only [τ, RingEquiv.coe_mk, Equiv.coe_fn_mk, starRingEnd_apply, star_star] using
        isConjInvariant_iff.mp hK (star z) hz,
      fun hz ↦ isConjInvariant_iff.mp hK z hz⟩)
    (fun hK _ hζ ↦ isConjInvariant_adjoin_rootOfUnity hK (Nat.Prime.ne_zero ‹_›) hζ.pow_eq_one)
    (fun _ _ hτ ↦ isConjInvariant_iff.mpr fun z hz ↦ hτ z hz)
    (fun r hr ↦ ⟨_, Complex.isPrimitiveRoot_exp r hr.ne_zero⟩) hq hK hζ
  have hconj : ∀ j : Fin (t + 1), IsConjInvariant (M j) := fun j ↦ by
    rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj
    · exact hM.2.1 ▸ hL
    · exact (hM.2.2 ⟨j.1, hj⟩).1
  have hstep : ∀ i : Fin t, ∃ (α : ℂ) (r : ℕ),
      r.Prime ∧ α ^ r ∈ M i.castSucc ∧
      M i.succ = (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)).toSubfield ∧
      IsIrreducibleRadical (M i.castSucc) α r := fun i ↦ (hM.2.2 i).2.2
  refine ⟨t, L, M, isConjInvariantPrimeRadicalChain_iff.mpr ⟨hM.1, hM.2.1, hconj, fun i ↦ ?_⟩,
    hζL, hstep⟩
  obtain ⟨α, r, hr, hα, hs, -⟩ := hstep i
  exact ⟨α, r, hr, hα, hs⟩

private lemma subfield_adjoin_eq_sup_adjoin {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) (γ : Ω) :
    (IntermediateField.adjoin K.toSubfield ({γ} : Set Ω)).toSubfield = (K ⊔ F⟮γ⟯).toSubfield := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    refine Set.union_subset ?_ (Set.singleton_subset_iff.mpr
      (le_sup_right (a := K) (b := F⟮γ⟯) (IntermediateField.mem_adjoin_simple_self F γ)))
    rintro _ ⟨x, rfl⟩
    exact le_sup_left (a := K) (b := F⟮γ⟯) x.2
  · let S : IntermediateField F Ω :=
      (IntermediateField.adjoin K.toSubfield ({γ} : Set Ω)).toSubfield.toIntermediateField
        fun c ↦ IntermediateField.algebraMap_mem
          (IntermediateField.adjoin K.toSubfield ({γ} : Set Ω))
          ⟨algebraMap F Ω c, K.algebraMap_mem c⟩
    exact fun x hx ↦ (sup_le (fun z hz ↦ IntermediateField.algebraMap_mem
      (IntermediateField.adjoin K.toSubfield ({γ} : Set Ω)) ⟨z, hz⟩)
      (IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self K.toSubfield γ)) : K ⊔ F⟮γ⟯ ≤ S) hx

private lemma isIrreducibleRadical_toSubfield_iff {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {K : IntermediateField F Ω} {α : Ω} {r : ℕ} :
    IsIrreducibleRadical K α r ↔ IsIrreducibleRadical K.toSubfield α r := by
  let e : K ≃+* K.toSubfield :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let pe : K[X] ≃+* (K.toSubfield)[X] := Polynomial.mapEquiv e
  have hmap : ∀ c : K, pe (X ^ r - C c) = X ^ r - C (e c) := fun c ↦ by
    simp [pe, Polynomial.mapEquiv_apply]
  constructor
  · intro h
    rcases isIrreducibleRadical_iff.mp h with ⟨hr, c, hc, hirr⟩
    refine isIrreducibleRadical_iff.mpr ⟨hr, e c, hc, ?_⟩
    rw [← hmap c]
    exact (MulEquiv.irreducible_iff pe.toMulEquiv).mpr hirr
  · intro h
    rcases isIrreducibleRadical_iff.mp h with ⟨hr, c, hc, hirr⟩
    refine isIrreducibleRadical_iff.mpr ⟨hr, e.symm c, hc, ?_⟩
    have hmap' : pe (X ^ r - C (e.symm c)) = X ^ r - C c := by rw [hmap, e.apply_symm_apply]
    exact (MulEquiv.irreducible_iff pe.toMulEquiv).mp (hmap'.symm ▸ hirr)

/-- **Gauss' theorem on roots of unity by irreducible radicals over any characteristic-0 field**:
for any intermediate field `K` of `AlgebraicClosure F`, prime `q`, and primitive `q`-th root of
unity `ζ`, there exists an irreducible prime-degree radical tower chain `K = M 0 ≤ ... ≤ M t = L`
with `ζ ∈ L`. -/
theorem exists_irreducible_prime_radical_chain_rootOfUnity
    {F : Type*} [Field F] [CharZero F] (K : IntermediateField F (AlgebraicClosure F))
    {q : ℕ} (hq : q.Prime) {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ q) :
    ∃ (t : ℕ) (L : IntermediateField F (AlgebraicClosure F))
      (M : Fin (t + 1) → IntermediateField F (AlgebraicClosure F)),
      M 0 = K ∧ M (Fin.last t) = L ∧ ζ ∈ L ∧
      ∀ i : Fin t, ∃ (α : AlgebraicClosure F) (r : ℕ),
        r.Prime ∧ IntermediateField.IsRadicalStep (M i.castSucc) (M i.succ) α r ∧
        IsIrreducibleRadical (M i.castSucc) α r := by
  let Inv : Subfield (AlgebraicClosure F) → Prop :=
    fun S ↦ (⊥ : IntermediateField F (AlgebraicClosure F)).toSubfield ≤ S
  have hK_inv : Inv K.toSubfield := fun _ ⟨c, hc⟩ ↦ hc ▸ K.algebraMap_mem c
  obtain ⟨t, L_sub, M_sub, hM, hL_inv, hζL⟩ := exists_subfield_irred_rootOfUnity_chain Inv
    (RingEquiv.refl _) (fun _ _ _ ↦ Iff.rfl)
    (fun {A _ ζ₀} hA _ _ ↦ le_trans hA fun z hz ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin A ({ζ₀} : Set _)) ⟨z, hz⟩)
    (fun hA hle _ ↦ le_trans hA hle)
    (fun r hr ↦ IsCyclotomicExtension.exists_isPrimitiveRoot (S := ({r} : Set ℕ))
      (AlgebraicClosure F) (AlgebraicClosure F) (Set.mem_singleton r) hr.ne_zero)
    hq hK_inv hζ
  have hinv_j : ∀ j : Fin (t + 1), Inv (M_sub j) := fun j ↦ by
    rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj
    · exact hM.2.1 ▸ hL_inv
    · exact (hM.2.2 ⟨j.1, hj⟩).1
  let M : Fin (t + 1) → IntermediateField F (AlgebraicClosure F) := fun j ↦
    (M_sub j).toIntermediateField fun c ↦
      hinv_j j ((⊥ : IntermediateField F (AlgebraicClosure F)).algebraMap_mem c)
  let L : IntermediateField F (AlgebraicClosure F) :=
    L_sub.toIntermediateField fun c ↦
      hL_inv ((⊥ : IntermediateField F (AlgebraicClosure F)).algebraMap_mem c)
  refine ⟨t, L, M, IntermediateField.toSubfield_inj.mp hM.1,
    IntermediateField.toSubfield_inj.mp hM.2.1, hζL, fun i ↦ ?_⟩
  obtain ⟨α, r, hr, hαr, hsucc, hirr⟩ := (hM.2.2 i).2.2
  have hsucc' : M i.succ = M i.castSucc ⊔ F⟮α⟯ := by
    apply IntermediateField.toSubfield_inj.mp
    change M_sub i.succ = (M i.castSucc ⊔ F⟮α⟯).toSubfield
    rw [hsucc]
    exact subfield_adjoin_eq_sup_adjoin (M i.castSucc) α
  exact ⟨α, r, hr, IntermediateField.isRadicalStep_iff.mpr ⟨hr.pos, hαr, hsucc'⟩,
    isIrreducibleRadical_toSubfield_iff.mpr hirr⟩

private lemma binomial_reducible_factor_primitiveRoot {Ω : Type*} [Field Ω]
    {K : Subfield Ω} {q : ℕ} (hq : q.Prime) {α : Ω} (hαq : α ^ q ∈ K)
    (hred : ¬ Irreducible (X ^ q - C (⟨α ^ q, hαq⟩ : K) : K[X])) :
    α ∈ K ∨ ∃ (b : K) (ζ : Ω), (b : Ω) ≠ 0 ∧ IsPrimitiveRoot ζ q ∧ α = ζ * (b : Ω) := by
  let a : K := ⟨α ^ q, hαq⟩
  obtain ⟨b, hb⟩ := (binomial_reducible_iff_exists_pow_eq hq a).mp hred
  have hb_pow : (b : Ω) ^ q = α ^ q := by
    have := congr_arg Subtype.val hb
    simpa only [SubmonoidClass.coe_pow] using this
  by_cases hb0 : b = 0
  · left
    have h0 : α ^ q = 0 := by rw [← hb_pow, hb0, ZeroMemClass.coe_zero, zero_pow hq.ne_zero]
    exact (pow_eq_zero_iff'.mp h0).1 ▸ K.zero_mem
  · have hb_ne : (b : Ω) ≠ 0 := Subtype.coe_ne_coe.mpr hb0
    let ζ : Ω := α / (b : Ω)
    by_cases hζ1 : ζ = 1
    · left
      exact (div_eq_one_iff_eq hb_ne).mp hζ1 ▸ b.2
    · right
      have hζ_pow : ζ ^ q = 1 := by rw [div_pow, ← hb_pow, div_self (pow_ne_zero q hb_ne)]
      have hζ_prim : IsPrimitiveRoot ζ q := by
        rw [IsPrimitiveRoot.iff_orderOf]
        rcases hq.eq_one_or_self_of_dvd (orderOf ζ) (orderOf_dvd_of_pow_eq_one hζ_pow) with
          h1 | hq'
        · exact (hζ1 (orderOf_eq_one_iff.mp h1)).elim
        · exact hq'
      exact ⟨b, ζ, hb_ne, hζ_prim, (div_mul_cancel₀ α hb_ne).symm⟩

/-- Over any characteristic-zero field `F`, a polynomial `f : F[X]` is solvable by radicals if and
only if it is solvable by irreducible radicals (`IsPolySolvableByIrreducibleRadicals f`). -/
theorem isPolySolvableByRadicals_iff_isPolySolvableByIrreducibleRadicals
    {F : Type*} [Field F] [CharZero F] (f : F[X]) :
    IsPolySolvableByRadicals f ↔ IsPolySolvableByIrreducibleRadicals f := by
  let IsIrredStep : IntermediateField F (AlgebraicClosure F) →
      IntermediateField F (AlgebraicClosure F) → Prop :=
    fun A B ↦ ∃ (α : AlgebraicClosure F) (r : ℕ),
      r.Prime ∧ IntermediateField.IsRadicalStep A B α r ∧ IsIrreducibleRadical A α r
  have hStep_le : ∀ {A B : IntermediateField F (AlgebraicClosure F)}, IsIrredStep A B → A ≤ B :=
    fun ⟨α, _, _, hs, _⟩ ↦ by
      rcases IntermediateField.isRadicalStep_iff.mp hs with ⟨_, _, rfl⟩
      exact le_sup_left
  constructor
  · intro hsolv
    obtain ⟨L, hroot_le_L, hL_tower⟩ :=
      (IntermediateField.isRadicallySolvable_iff _ _).mp
        ((isPolySolvableByRadicals_iff_isRadicallySolvable f).mp hsolv)
    obtain ⟨n, N, hN⟩ := exists_prime_radical_tower_of_isRadicalTower hL_tower
    rcases isPrimeRadicalTowerChain_iff.mp hN with ⟨hN0, hNlast, hNstep⟩
    have hmain : ∀ m : Fin (n + 1),
        ∃ (t : ℕ) (L' : IntermediateField F (AlgebraicClosure F))
          (M : Fin (t + 1) → IntermediateField F (AlgebraicClosure F)),
          PredChain IsIrredStep (⊥ : IntermediateField F (AlgebraicClosure F)) L' M ∧
            N m ≤ L' := by
      intro m
      induction m using Fin.induction with
      | zero => exact ⟨0, ⊥, fun _ ↦ ⊥, predChain_refl _ ⊥, hN0.le⟩
      | succ i ih =>
        obtain ⟨t, K_m, M, hM, hle⟩ := ih
        obtain ⟨α, q, hstep_p⟩ := hNstep i
        rcases isPrimeRadicalStep_iff.mp hstep_p with ⟨hq, hstep_i⟩
        rcases IntermediateField.isRadicalStep_iff.mp hstep_i with ⟨-, hαq, hNi_succ⟩
        have hαq_Km : α ^ q ∈ K_m := hle hαq
        have hNi_le : ∀ E : IntermediateField F (AlgebraicClosure F),
            K_m ≤ E → α ∈ E → N i.succ ≤ E := fun E hKE hαE ↦ by
          rw [hNi_succ]
          exact sup_le (le_trans hle hKE) (IntermediateField.adjoin_simple_le_iff.mpr hαE)
        by_cases hirr : Irreducible (X ^ q - C (⟨α ^ q, hαq_Km⟩ : K_m) : K_m[X])
        · let K_next := K_m ⊔ F⟮α⟯
          exact ⟨t + 1, K_next, Fin.snoc M K_next, predChain_snoc hM
            ⟨α, q, hq, IntermediateField.isRadicalStep_iff.mpr ⟨hq.pos, hαq_Km, rfl⟩,
              isIrreducibleRadical_iff.mpr ⟨hq.pos, ⟨α ^ q, hαq_Km⟩, rfl, hirr⟩⟩,
            hNi_le K_next le_sup_left (le_sup_right (a := K_m) (b := F⟮α⟯)
              (IntermediateField.mem_adjoin_simple_self F α))⟩
        · have hirr' : ¬ Irreducible (X ^ q - C (⟨α ^ q, hαq_Km⟩ : K_m.toSubfield) :
              K_m.toSubfield[X]) := fun h ↦ hirr <| by
            have h' := (isIrreducibleRadical_toSubfield_iff (K := K_m) (α := α) (r := q)).mpr
              (isIrreducibleRadical_iff.mpr ⟨hq.pos, ⟨α ^ q, hαq_Km⟩, rfl, h⟩)
            rcases isIrreducibleRadical_iff.mp h' with ⟨-, c, hc, hcirr⟩
            have hc_eq : c = ⟨α ^ q, hαq_Km⟩ := Subtype.ext hc.symm
            exact hc_eq ▸ hcirr
          rcases binomial_reducible_factor_primitiveRoot hq hαq_Km hirr' with
            hα_mem | ⟨b, ζ, -, hζ_prim, hα_eq⟩
          · exact ⟨t, K_m, M, hM, hNi_le K_m le_rfl hα_mem⟩
          · obtain ⟨t', K_next, M', h0', hlast', hζ_mem, hstep'⟩ :=
              exists_irreducible_prime_radical_chain_rootOfUnity K_m hq hζ_prim
            have hM' : PredChain IsIrredStep K_m K_next M' := ⟨h0', hlast', hstep'⟩
            have hKm_le : K_m ≤ K_next := predChain_le hStep_le hM'
            obtain ⟨t_tot, M_tot, hM_tot⟩ := predChain_trans hM hM'
            exact ⟨t_tot, K_next, M_tot, hM_tot,
              hNi_le K_next hKm_le (hα_eq ▸ K_next.mul_mem hζ_mem (hKm_le b.2))⟩
    obtain ⟨t, L', M, hM, hLn_le⟩ := hmain (Fin.last n)
    refine isPolySolvableByIrreducibleRadicals_iff.mpr ⟨t, M, hM.1, ?_, fun i ↦ ?_⟩
    · rw [hM.2.1]
      exact le_trans hroot_le_L (hNlast ▸ hLn_le)
    · obtain ⟨α, q, -, hstep, hirr⟩ := hM.2.2 i
      exact ⟨α, q, hstep, hirr⟩
  · intro hirr
    obtain ⟨t, M, h0, hle, hstep⟩ := isPolySolvableByIrreducibleRadicals_iff.mp hirr
    have hchain : IntermediateField.IsRadicalTowerChain
        (⊥ : IntermediateField F (AlgebraicClosure F)) (M (Fin.last t)) M :=
      IntermediateField.isRadicalTowerChain_iff.mpr
        ⟨h0, rfl, fun i ↦ let ⟨α, q, hs, _⟩ := hstep i; ⟨α, q, hs⟩⟩
    have htower : IntermediateField.IsRadicalTower
        (⊥ : IntermediateField F (AlgebraicClosure F)) (M (Fin.last t)) :=
      IntermediateField.isRadicalTower_iff_exists_isRadicalTowerChain.mpr ⟨t, M, hchain⟩
    exact isPolySolvableByRadicals_def f ▸ le_trans hle htower.le_solvableByRad

/-! ### Pan–Chen / Skopenkov conjugation-invariant irreducible radical chain (Section 4) -/

/-- **Pan–Chen / Skopenkov theorem**: every nonzero solvable polynomial `f : K[X]` over a
conjugation-invariant subfield `K : Subfield ℂ` has all its complex roots contained in the
terminal field `L` of a conjugation-invariant prime-degree radical chain `K = M 0 ≤ ... ≤ M t = L`
whose every step adjoins an irreducible prime-degree radical. -/
theorem exists_conjInvariant_irreducible_prime_radical_chain_of_solvable
    {K : Subfield ℂ} (hK : IsConjInvariant K) {f : K[X]} (hf0 : f ≠ 0)
    (hsolv : IsPolySolvableByRadicals f) :
    ∃ (t : ℕ) (L : Subfield ℂ) (M : Fin (t + 1) → Subfield ℂ),
      IsConjInvariantPrimeRadicalChain K L M ∧
      (∀ z : ℂ, aeval z f = 0 → z ∈ L) ∧
      ∀ i : Fin t, ∃ (α : ℂ) (q : ℕ),
        q.Prime ∧ α ^ q ∈ M i.castSucc ∧
        M i.succ = (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)).toSubfield ∧
        IsIrreducibleRadical (M i.castSucc) α q := by
  obtain ⟨n, L₀, N, hN, hroots⟩ := exists_conjInvariant_prime_radical_chain_of_solvable hK hf0 hsolv
  rcases isConjInvariantPrimeRadicalChain_iff.mp hN with ⟨hN0, hNlast, hNconj, hNstep⟩
  have hmain : ∀ m : Fin (n + 1),
      ∃ (t : ℕ) (L' : Subfield ℂ) (M : Fin (t + 1) → Subfield ℂ),
        PredChain (InvIrredSubfieldStep IsConjInvariant) K L' M ∧ IsConjInvariant L' ∧
          N m ≤ L' := by
    intro m
    induction m using Fin.induction with
    | zero => exact ⟨0, K, fun _ ↦ K, predChain_refl _ K, hK, hN0.le⟩
    | succ i ih =>
      obtain ⟨t, K_m, M, hM, hKm_conj, hle⟩ := ih
      obtain ⟨α, q, hq, hαq, hNi_succ⟩ := hNstep i
      have hαq_Km : α ^ q ∈ K_m := hle hαq
      let a : K_m := ⟨α ^ q, hαq_Km⟩
      have hNi_le : ∀ E : Subfield ℂ, K_m ≤ E → α ∈ E → N i.succ ≤ E := fun E hKE hαE ↦ by
        rw [hNi_succ, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        exact Set.union_subset (fun _ ⟨x, hx⟩ ↦ hx ▸ hKE (hle x.2))
          (Set.singleton_subset_iff.mpr hαE)
      by_cases hirr : Irreducible (X ^ q - C a : K_m[X])
      · let K_next : Subfield ℂ := (IntermediateField.adjoin K_m ({α} : Set ℂ)).toSubfield
        have hKm_le_next : K_m ≤ K_next := fun z hz ↦
          IntermediateField.algebraMap_mem (IntermediateField.adjoin K_m ({α} : Set ℂ)) ⟨z, hz⟩
        have hα_next : α ∈ K_next := IntermediateField.mem_adjoin_simple_self K_m α
        have hstar_next : star α ∈ K_next := by
          have hα_in_Ni : α ∈ N i.succ := by
            rw [hNi_succ]
            exact IntermediateField.mem_adjoin_simple_self (N i.castSucc) α
          have hstar_Ni := isConjInvariant_iff.mp (hNconj i.succ) α hα_in_Ni
          exact hNi_le K_next hKm_le_next hα_next hstar_Ni
        have hK_next_conj : IsConjInvariant K_next :=
          (isConjInvariant_adjoin_singleton_iff hKm_conj α).mpr hstar_next
        have hstep : InvIrredSubfieldStep IsConjInvariant K_m K_next :=
          ⟨hKm_conj, hK_next_conj, α, q, hq, hαq_Km, rfl,
            isIrreducibleRadical_iff.mpr ⟨hq.pos, a, rfl, hirr⟩⟩
        exact ⟨t + 1, K_next, Fin.snoc M K_next, predChain_snoc hM hstep, hK_next_conj,
          hNi_le K_next hKm_le_next hα_next⟩
      · rcases binomial_reducible_factor_primitiveRoot hq hαq_Km hirr with
          hα_mem | ⟨b, ζ, -, hζ_prim, hα_eq⟩
        · exact ⟨t, K_m, M, hM, hKm_conj, hNi_le K_m le_rfl hα_mem⟩
        · obtain ⟨t', K_next, M', hM'_chain, hζ_mem, hM'_step⟩ :=
            exists_conjInvariant_irreducible_prime_radical_chain_rootOfUnity hKm_conj hq hζ_prim
          rcases isConjInvariantPrimeRadicalChain_iff.mp hM'_chain with
            ⟨hM'0, hM'last, hM'conj, -⟩
          have hK_next_conj : IsConjInvariant K_next := hM'last ▸ hM'conj (Fin.last t')
          have hM' : PredChain (InvIrredSubfieldStep IsConjInvariant) K_m K_next M' :=
            ⟨hM'0, hM'last, fun j ↦ ⟨hM'conj j.castSucc, hM'conj j.succ, hM'_step j⟩⟩
          have hKm_le : K_m ≤ K_next := predChain_le invIrredSubfieldStep_le hM'
          obtain ⟨t_tot, M_tot, hM_tot⟩ := predChain_trans hM hM'
          exact ⟨t_tot, K_next, M_tot, hM_tot, hK_next_conj,
            hNi_le K_next hKm_le (hα_eq ▸ K_next.mul_mem hζ_mem (hKm_le b.2))⟩
  obtain ⟨t, L, M, hM, hL_conj, hLn_le⟩ := hmain (Fin.last n)
  have hconj : ∀ j : Fin (t + 1), IsConjInvariant (M j) := fun j ↦ by
    rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj
    · exact hM.2.1 ▸ hL_conj
    · exact (hM.2.2 ⟨j.1, hj⟩).1
  have hstep : ∀ i : Fin t, ∃ (α : ℂ) (q : ℕ),
      q.Prime ∧ α ^ q ∈ M i.castSucc ∧
      M i.succ = (IntermediateField.adjoin (M i.castSucc) ({α} : Set ℂ)).toSubfield ∧
      IsIrreducibleRadical (M i.castSucc) α q := fun i ↦ (hM.2.2 i).2.2
  refine ⟨t, L, M, isConjInvariantPrimeRadicalChain_iff.mpr ⟨hM.1, hM.2.1, hconj, fun i ↦ ?_⟩,
    fun z hz ↦ hLn_le (hNlast ▸ hroots z hz), hstep⟩
  obtain ⟨α, q, hq, hα, hs, -⟩ := hstep i
  exact ⟨α, q, hq, hα, hs⟩

/-! ### Erratum: cyclotomic Lagrange resolvents (Stewart (21.9) prose slip) -/

private lemma finrank_adjoin_rat_primitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = n.totient := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hζ_int : IsIntegral ℚ ζ := IsIntegral.of_pow hn (hζ.pow_eq_one ▸ isIntegral_one)
  rw [IntermediateField.adjoin.finrank hζ_int]
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hn
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hirr, Polynomial.natDegree_cyclotomic]

/-- **Erratum (disproof of prose slip)**: if `p ≥ 3` is prime, `ε₁` is a primitive `(p - 1)`-th
root of unity, and `ε₂` is a primitive `p`-th root of unity, then NO family `β : Fin (p - 1) → ℂ`
with `β i ∈ ℤ[ε₁]` can satisfy `ε₂ ∈ ℚ(ε₁, β₀, ..., β_{p-2})`, because
`ℚ(ε₁, β₀, ..., β_{p-2}) = ℚ(ε₁)` has degree `φ(p - 1) < p - 1 = [ℚ(ε₂) : ℚ]`. -/
theorem erratum_cyclotomic_beta_not_in_previous {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {ε₁ ε₂ : ℂ} (hε₁ : IsPrimitiveRoot ε₁ (p - 1)) (hε₂ : IsPrimitiveRoot ε₂ p)
    (β : Fin (p - 1) → ℂ) (hβ : ∀ i, β i ∈ Subring.closure ({ε₁} : Set ℂ)) :
    ε₂ ∉ IntermediateField.adjoin ℚ ({ε₁} ∪ Set.range β) := by
  let K₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ε₁} : Set ℂ)
  let K₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ε₂} : Set ℂ)
  have hsub_K₁ : ∀ x ∈ Subring.closure ({ε₁} : Set ℂ), x ∈ K₁ :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.mem_adjoin_simple_self ℚ ε₁))
  have hadj_eq : IntermediateField.adjoin ℚ ({ε₁} ∪ Set.range β) = K₁ := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ ?_)
      (IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left)
    rcases hz with h1 | ⟨i, rfl⟩
    · exact Set.mem_singleton_iff.mp h1 ▸ IntermediateField.mem_adjoin_simple_self ℚ ε₁
    · exact hsub_K₁ (β i) (hβ i)
  rw [hadj_eq]
  intro hε₂_mem
  have hε₁_int : IsIntegral ℚ ε₁ :=
    IsIntegral.of_pow (by omega : 0 < p - 1) (hε₁.pow_eq_one ▸ isIntegral_one)
  have _ : FiniteDimensional ℚ K₁ := IntermediateField.adjoin.finiteDimensional hε₁_int
  have hfin_le : Module.finrank ℚ K₂ ≤ Module.finrank ℚ K₁ :=
    Submodule.finrank_mono (show K₂.toSubmodule ≤ K₁.toSubmodule from
      IntermediateField.adjoin_simple_le_iff.mpr hε₂_mem)
  rw [finrank_adjoin_rat_primitiveRoot hp.pos hε₂,
    finrank_adjoin_rat_primitiveRoot (by omega : 0 < p - 1) hε₁,
    Nat.totient_prime hp] at hfin_le
  have hlt : (p - 1).totient < p - 1 := Nat.totient_lt (p - 1) (by omega)
  omega

private lemma coprime_sub_one_self {p : ℕ} (hp : 0 < p) : (p - 1).Coprime p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd : (p - 1).gcd p ∣ 1 := by
    have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (p - 1) p) (Nat.gcd_dvd_left (p - 1) p)
    rwa [Nat.sub_sub_self hp] at hsub
  exact Nat.eq_one_of_dvd_one hdvd

private lemma isPrimitiveRoot_pow_eq_pow_iff {M : Type*} [Field M] {ζ : M} {n : ℕ}
    [NeZero n] (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD n] := by
  let u : Mˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne n))
  have hu : IsPrimitiveRoot u n := IsPrimitiveRoot.coe_units_iff.mp hζ
  have heq : ζ ^ a = ζ ^ b ↔ u ^ a = u ^ b := by
    rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; rfl
  rw [heq, pow_eq_pow_iff_modEq, ← hu.eq_orderOf]

private lemma adjoin_rat_isCyclotomicExtension {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ := hζ.adjoin_isCyclotomicExtension ℚ
  have hζ_int : IsIntegral ℚ ζ := IsIntegral.of_pow hn (hζ.pow_eq_one ▸ isIntegral_one)
  have htop := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (F := ℚ) hζ_int.isAlgebraic
  exact IsCyclotomicExtension.equiv {n} ℚ (Algebra.adjoin ℚ ({ζ} : Set ℂ))
    (Subalgebra.equivOfEq _ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).toSubalgebra htop.symm)

/-- **Sharp repair of the cyclotomic Lagrange resolvent step**: for every prime `p ≥ 3`,
primitive `(p - 1)`-th root of unity `ε₁`, and primitive `p`-th root of unity `ε₂`, there exist
`β : Fin (p - 1) → ℂ` such that `(β i) ^ (p - 1) ∈ ℤ[ε₁]` for all `i` and
`ε₂ ∈ ℚ(ε₁, β₀, ..., β_{p-2})`. -/
theorem repair_lagrange_resolvents_cyclotomic {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {ε₁ ε₂ : ℂ} (hε₁ : IsPrimitiveRoot ε₁ (p - 1)) (hε₂ : IsPrimitiveRoot ε₂ p) :
    ∃ β : Fin (p - 1) → ℂ,
      (∀ i, (β i) ^ (p - 1) ∈ Subring.closure ({ε₁} : Set ℂ)) ∧
      ε₂ ∈ IntermediateField.adjoin ℚ ({ε₁} ∪ Set.range β) := by
  let m : ℕ := p - 1
  have hm_gt : 1 < m := by omega
  have hm_pos : 0 < m := by omega
  have hm_cop : m.Coprime p := coprime_sub_one_self hp.pos
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (m * p) := ⟨(Nat.mul_pos hm_pos hp.pos).ne'⟩
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let expg : ℕ → ℕ := fun j ↦ ((g ^ j : (ZMod p)ˣ) : ZMod p).val
  let β : Fin m → ℂ := fun i ↦
    ∑ j : Fin m, ε₁ ^ ((i : ℕ) * (j : ℕ)) * ε₂ ^ expg (j : ℕ)
  refine ⟨β, ?_, ?_⟩
  · let ζ : ℂ := ε₁ * ε₂
    have hζ : IsPrimitiveRoot ζ (m * p) := by
      rw [IsPrimitiveRoot.iff_orderOf]
      have hord := (Commute.all ε₁ ε₂).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [← hε₁.eq_orderOf, ← hε₂.eq_orderOf]; exact hm_cop)
      rwa [← hε₁.eq_orderOf, ← hε₂.eq_orderOf] at hord
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    have hζ_int : IsIntegral ℚ ζ :=
      IsIntegral.of_pow (Nat.mul_pos hm_pos hp.pos) (hζ.pow_eq_one ▸ isIntegral_one)
    have _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hζ_int
    have _ : NumberField L := ⟨⟩
    have _ : IsCyclotomicExtension {m * p} ℚ L :=
      adjoin_rat_isCyclotomicExtension (Nat.mul_pos hm_pos hp.pos) hζ
    have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {m * p} ℚ L
    have hirr_mp : Irreducible (Polynomial.cyclotomic (m * p) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (Nat.mul_pos hm_pos hp.pos)
    have hε₁_L : ε₁ ∈ L := by
      let u₁ := (Nat.chineseRemainder hm_cop 1 0).1
      have hu₁ := (Nat.chineseRemainder hm_cop 1 0).2
      have heq : ζ ^ u₁ = ε₁ := by
        rw [mul_pow, (isPrimitiveRoot_pow_eq_pow_iff hε₁ u₁ 1).mpr hu₁.1, pow_one,
          (isPrimitiveRoot_pow_eq_pow_iff hε₂ u₁ 0).mpr hu₁.2, pow_zero, mul_one]
      exact heq ▸ pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) u₁
    have hε₂_L : ε₂ ∈ L := by
      let u₂ := (Nat.chineseRemainder hm_cop 0 1).1
      have hu₂ := (Nat.chineseRemainder hm_cop 0 1).2
      have heq : ζ ^ u₂ = ε₂ := by
        rw [mul_pow, (isPrimitiveRoot_pow_eq_pow_iff hε₁ u₂ 0).mpr hu₂.1, pow_zero, one_mul,
          (isPrimitiveRoot_pow_eq_pow_iff hε₂ u₂ 1).mpr hu₂.2, pow_one]
      exact heq ▸ pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) u₂
    let ε₁L : L := ⟨ε₁, hε₁_L⟩
    let ε₂L : L := ⟨ε₂, hε₂_L⟩
    have hε₁L : IsPrimitiveRoot ε₁L m :=
      (IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp hε₁
    have hε₂L : IsPrimitiveRoot ε₂L p :=
      (IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp hε₂
    let a_g : ℕ := ((g : (ZMod p)ˣ) : ZMod p).val
    let k_cr := (Nat.chineseRemainder hm_cop 1 a_g).1
    have hk_cr := (Nat.chineseRemainder hm_cop 1 a_g).2
    have hk_cop_mp : k_cr.Coprime (m * p) :=
      (by rw [Nat.Coprime, hk_cr.1.gcd_eq, Nat.gcd_one_left] : k_cr.Coprime m).mul_right
        (by rw [Nat.Coprime, hk_cr.2.gcd_eq]; exact ZMod.val_coe_unit_coprime g)
    let u : (ZMod (m * p))ˣ := ZMod.unitOfCoprime k_cr hk_cop_mp
    let σ₀ : L ≃ₐ[ℚ] L := (IsCyclotomicExtension.autEquivPow L hirr_mp).symm u
    have hσ₀_ε₁ : σ₀ ε₁L = ε₁L := by
      have hpow : ε₁L ^ (m * p) = 1 := by rw [pow_mul, hε₁L.pow_eq_one, one_pow]
      rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr_mp σ₀ hpow,
        MulEquiv.apply_symm_apply]
      have hval_mod : (u : ZMod (m * p)).val ≡ 1 [MOD m] :=
        (ZMod.val_natCast (m * p) k_cr) ▸
          (Nat.mod_modEq k_cr (m * p)).of_dvd (dvd_mul_right m p) |>.trans hk_cr.1
      simpa only [pow_one] using (isPrimitiveRoot_pow_eq_pow_iff hε₁L _ 1).mpr hval_mod
    have hσ₀_ε₂ : σ₀ ε₂L = ε₂L ^ a_g := by
      have hpow : ε₂L ^ (m * p) = 1 := by rw [mul_comm, pow_mul, hε₂L.pow_eq_one, one_pow]
      rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr_mp σ₀ hpow,
        MulEquiv.apply_symm_apply]
      have hval_mod : (u : ZMod (m * p)).val ≡ a_g [MOD p] :=
        (ZMod.val_natCast (m * p) k_cr) ▸
          (Nat.mod_modEq k_cr (m * p)).of_dvd (dvd_mul_left p m) |>.trans hk_cr.2
      exact (isPrimitiveRoot_pow_eq_pow_iff hε₂L _ a_g).mpr hval_mod
    let KL : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({ε₁L} : Set L)
    let H : Subgroup (L ≃ₐ[ℚ] L) := KL.fixingSubgroup
    have hH_le : H ≤ Subgroup.zpowers σ₀ := by
      intro σ hσ
      have hσε₁ : σ ε₁L = ε₁L := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ ε₁L
        (IntermediateField.mem_adjoin_simple_self ℚ ε₁L)
      let w : (ZMod (m * p))ˣ := IsCyclotomicExtension.autEquivPow L hirr_mp σ
      have hw_m : (w : ZMod (m * p)).val ≡ 1 [MOD m] := by
        have hpow : ε₁L ^ (m * p) = 1 := by rw [pow_mul, hε₁L.pow_eq_one, one_pow]
        have hspec := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr_mp σ hpow
        rw [hσε₁] at hspec
        exact (isPrimitiveRoot_pow_eq_pow_iff hε₁L _ 1).mp
          (by simpa only [pow_one] using hspec.symm)
      obtain ⟨k, hk⟩ := hg (ZMod.unitsMap (dvd_mul_left p m) w)
      obtain ⟨r, hr⟩ := mem_powers_iff_mem_zpowers.mpr ⟨k, hk⟩
      have hw_eq : w = u ^ r := by
        apply Units.ext
        apply (ZMod.chineseRemainder hm_cop).injective
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
        conv_lhs => rw [← ZMod.natCast_zmod_val (w : ZMod (m * p))]
        rw [map_natCast, map_natCast]
        apply Prod.ext
        · change ((w : ZMod (m * p)).val : ZMod m) = ((k_cr ^ r : ℕ) : ZMod m)
          rw [Nat.cast_pow, (ZMod.natCast_eq_natCast_iff _ _ m).mpr hw_m, Nat.cast_one,
            (ZMod.natCast_eq_natCast_iff _ _ m).mpr hk_cr.1, Nat.cast_one, one_pow]
        · change ((w : ZMod (m * p)).val : ZMod p) = ((k_cr ^ r : ℕ) : ZMod p)
          have hw2 : ((w : ZMod (m * p)).val : ZMod p) = (g ^ r : (ZMod p)ˣ) := by
            rw [← ZMod.cast_natCast (dvd_mul_left p m), ZMod.natCast_zmod_val,
              ← ZMod.unitsMap_val (dvd_mul_left p m) w, ← hr]
          have ha_eq : (k_cr : ZMod p) = (g : (ZMod p)ˣ) := by
            simpa [a_g] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hk_cr.2
          rw [hw2, Nat.cast_pow, ha_eq, Units.val_pow_eq_pow_val]
      refine ⟨(r : ℤ), ?_⟩
      apply (IsCyclotomicExtension.autEquivPow L hirr_mp).injective
      change (IsCyclotomicExtension.autEquivPow L hirr_mp) (σ₀ ^ (r : ℤ)) = _
      rw [zpow_natCast, map_pow, MulEquiv.apply_symm_apply]
      exact hw_eq.symm
    intro i
    let βL : L := ∑ j : Fin m, ε₁L ^ ((i : ℕ) * (j : ℕ)) * ε₂L ^ expg (j : ℕ)
    have hβL_coe : (βL : ℂ) = β i := by
      change L.val (∑ j : Fin m, _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow, map_pow]; rfl
    have hσ_shift : ε₁L ^ (i : ℕ) * σ₀ βL = βL := by
      rw [map_sum, Finset.mul_sum]
      have hterm : ∀ j : Fin m,
          ε₁L ^ (i : ℕ) * σ₀ (ε₁L ^ ((i : ℕ) * (j : ℕ)) * ε₂L ^ expg (j : ℕ)) =
          ε₁L ^ ((i : ℕ) * ((j + 1 : Fin m) : ℕ)) * ε₂L ^ expg ((j + 1 : Fin m) : ℕ) := by
        intro j
        rw [map_mul, map_pow, map_pow, hσ₀_ε₁, hσ₀_ε₂, ← pow_mul]
        have hmod_m : (i : ℕ) * ((j + 1 : Fin m) : ℕ) ≡ (i : ℕ) * ((j : ℕ) + 1) [MOD m] :=
          Nat.ModEq.mul_left (i : ℕ) (by
            rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 from Nat.mod_eq_of_lt hm_gt]
            exact Nat.mod_modEq _ m)
        have hg_eq : g ^ ((j + 1 : Fin m) : ℕ) = g ^ ((j : ℕ) + 1) := by
          rcases (by omega : (j : ℕ) + 1 < m ∨ (j : ℕ) + 1 = m) with hlt | heq
          · rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 from Nat.mod_eq_of_lt hm_gt,
              Nat.mod_eq_of_lt hlt]
          · have hg_m : g ^ m = 1 := by
              have hcard : g ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
              rwa [ZMod.card_units p] at hcard
            rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 from Nat.mod_eq_of_lt hm_gt, heq,
              Nat.mod_self, pow_zero, hg_m]
        have hmod_p : a_g * expg (j : ℕ) ≡ expg ((j + 1 : Fin m) : ℕ) [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
          simp only [expg, a_g, ZMod.natCast_zmod_val]
          rw [hg_eq, pow_succ', Units.val_mul]
        rw [← mul_assoc, ← pow_add, show (i : ℕ) + (i : ℕ) * (j : ℕ) = (i : ℕ) * ((j : ℕ) + 1)
            from by ring,
          ((isPrimitiveRoot_pow_eq_pow_iff hε₁L _ _).mpr hmod_m).symm,
          (isPrimitiveRoot_pow_eq_pow_iff hε₂L _ _).mpr hmod_p]
      calc ∑ j : Fin m, ε₁L ^ (i : ℕ) * σ₀ (ε₁L ^ ((i : ℕ) * (j : ℕ)) * ε₂L ^ expg (j : ℕ))
          = ∑ j : Fin m,
              ε₁L ^ ((i : ℕ) * ((j + 1 : Fin m) : ℕ)) * ε₂L ^ expg ((j + 1 : Fin m) : ℕ) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = βL := Equiv.sum_comp (Equiv.addRight (1 : Fin m))
            (fun j : Fin m ↦ ε₁L ^ ((i : ℕ) * (j : ℕ)) * ε₂L ^ expg (j : ℕ))
    have hσ₀_pow : σ₀ (βL ^ m) = βL ^ m := by
      have hpow_m := congr_arg (fun x : L ↦ x ^ m) hσ_shift
      rwa [mul_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul, hε₁L.pow_eq_one, one_pow,
        one_mul, ← map_pow] at hpow_m
    have hβ_pow_KL : βL ^ m ∈ KL := by
      rw [← IsGalois.fixedField_fixingSubgroup KL, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hstab : Subgroup.zpowers σ₀ ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) (βL ^ m) :=
        Subgroup.zpowers_le.mpr hσ₀_pow
      exact hstab (hH_le hσ)
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ε₁} : Set ℂ)
    have hε₁_int : IsIntegral ℚ ε₁ := IsIntegral.of_pow hm_pos (hε₁.pow_eq_one ▸ isIntegral_one)
    have _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hε₁_int
    have _ : NumberField K := ⟨⟩
    let ε₁K : K := ⟨ε₁, IntermediateField.mem_adjoin_simple_self ℚ ε₁⟩
    have hε₁K : IsPrimitiveRoot ε₁K m :=
      (IsPrimitiveRoot.map_iff_of_injective K.val.injective).mp hε₁
    have _ : IsCyclotomicExtension {m} ℚ K := adjoin_rat_isCyclotomicExtension hm_pos hε₁
    have hβ_in_K : (β i) ^ m ∈ K := by
      let S : IntermediateField ℚ L := K.comap L.val
      have hKL_le : KL ≤ S := IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self ℚ ε₁)
      have hmem : L.val (βL ^ m) ∈ K := hKL_le hβ_pow_KL
      rw [map_pow] at hmem
      change (βL : ℂ) ^ m ∈ K at hmem
      rwa [hβL_coe] at hmem
    have hβ_int_C : IsIntegral ℤ ((β i) ^ m) :=
      IsIntegral.pow (IsIntegral.sum _ fun j _ ↦
        ((hε₁.isIntegral hm_pos).pow _).mul ((hε₂.isIntegral hp.pos).pow _)) m
    have hβ_int_K : IsIntegral ℤ (⟨(β i) ^ m, hβ_in_K⟩ : K) :=
      (isIntegral_algebraMap_iff (A := K) (B := ℂ)).mp
        (show IsIntegral ℤ (algebraMap K ℂ ⟨(β i) ^ m, hβ_in_K⟩) from hβ_int_C)
    obtain ⟨yAlg, hyAlg⟩ :=
      (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hε₁K).isIntegral_iff.mp
        hβ_int_K
    have hy_coe : ((yAlg : K) : ℂ) = (β i) ^ m := congr_arg Subtype.val hyAlg
    rw [← hy_coe]
    refine Algebra.adjoin_induction
      (p := fun (z : K) _ ↦ (z : ℂ) ∈ Subring.closure ({ε₁} : Set ℂ))
      (fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ Subring.subset_closure (Set.mem_singleton ε₁))
      (fun r ↦ intCast_mem _ r) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun _ _ _ _ hx hy ↦ mul_mem hx hy) yAlg.2
  · have hsum : ∑ i : Fin m, β i = (m : ℂ) * ε₂ := by
      calc ∑ i : Fin m, β i
          = ∑ j : Fin m, (∑ i : Fin m, (ε₁ ^ (j : ℕ)) ^ (i : ℕ)) * ε₂ ^ expg (j : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (i : ℕ) (j : ℕ), pow_mul]
        _ = (m : ℂ) * ε₂ := by
            rw [Finset.sum_eq_single (0 : Fin m)]
            · simp only [expg, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_pow,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                Units.val_one]
              rw [ZMod.val_one p, pow_one]
            · intro j _ hj0
              have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h0 ↦ hj0 (Fin.ext h0))
              have hne1 : ε₁ ^ (j : ℕ) ≠ 1 := hε₁.pow_ne_one_of_pos_of_lt hj_pos.ne' j.isLt
              have hgeom0 : ∑ i : Fin m, (ε₁ ^ (j : ℕ)) ^ (i : ℕ) = 0 := by
                rw [Fin.sum_univ_eq_sum_range]
                apply mul_left_cancel₀ (sub_ne_zero.mpr hne1)
                rw [mul_zero, mul_geom_sum, ← pow_mul, mul_comm (j : ℕ) m, pow_mul,
                  hε₁.pow_eq_one, one_pow, sub_self]
              rw [hgeom0, zero_mul]
            · exact fun h ↦ (h (Finset.mem_univ 0)).elim
    let E := IntermediateField.adjoin ℚ ({ε₁} ∪ Set.range β)
    have hsum_mem : (m : ℂ) * ε₂ ∈ E :=
      hsum ▸ sum_mem fun i _ ↦ IntermediateField.subset_adjoin ℚ _ (Set.mem_union_right _ ⟨i, rfl⟩)
    have hm_mem : (m : ℂ) ∈ E := by
      simpa only [map_natCast] using E.algebraMap_mem (m : ℚ)
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simpa only [mul_div_cancel_left₀ ε₂ hm_ne] using E.div_mem hsum_mem hm_mem

end Papers.arxiv_2406_14221
