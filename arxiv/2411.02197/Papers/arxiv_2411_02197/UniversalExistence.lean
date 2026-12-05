module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.IndependentFamily
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2411_02197.Coverage
public import Papers.arxiv_2411_02197.Defs
public import Papers.arxiv_2411_02197.SubmodularCoupling

import all Papers.arxiv_2411_02197.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Existence of Universal Set Functions on $(\mathbb{Z}, 2^{\mathbb{Z}})$

This module formalizes Sections 4.1–4.2 of Kristóf Bérczi, Boglárka Gehér, András Imolay, László
Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products via Submodular Coupling*
(`arXiv:2411.02197v3`), under standard Lean axioms. Applications to universal polymatroids,
matroid rank functions, and universal coverage functions appear in
`Papers.«arxiv-2411.02197».UniversalApplications`.

## Main declarations

* `exists_continuum_independent_family_int`: continuum-sized independent family of subsets of
  `ℤ` (`\label{lem:independent}`).
* `exists_isMultiCoupling_of_isLiftableProperty`: inductive extension of two-factor liftability to
  arbitrary positive finite multi-couplings.
* `exists_universal_setFn_on_int`: general Tychonoff compactness existence theorem for universal
  set functions on `(ℤ, univ)` (`\label{thm:countable}`).
* `zeroProp`, `not_exists_universal_zeroProperty`, `universal_imp_exists_finite_normalized`,
  `not_exists_extension_of_empty_part`, `not_exists_quotient_both_empty_zero_and_one`: boundary
  counterexamples justifying non-vacuity in Theorem 4.2, nonempty parts in `IsExtendableProperty`,
  and `φ ∅ = 0` in Corollary 4.3.

See `README.md#formalization-notes` for Section 4 boundary notes: the non-vacuity assumption
in Theorem 4.2 and the `φ ∅ = 0` condition in Corollary 4.3.
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function MeasureTheory
open scoped Cardinal

universe u

/-! ### 0. Private Unfolding Helpers for Universal Property Predicates -/

section PropertyHelpers

private lemma isSetFnProperty_iff {P : SetFnProperty.{u}} :
    IsSetFnProperty P ↔
      ∀ {J₁ J₂ : Type u} {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
        (h₁ : IsSetAlgebra ℬ₁) (h₂ : IsSetAlgebra ℬ₂) {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ},
        IsIsoSetFn ℬ₁ ℬ₂ φ₁ φ₂ → (P ℬ₁ h₁ φ₁ ↔ P ℬ₂ h₂ φ₂) := by rfl

private lemma isFinitaryProperty_iff {P : SetFnProperty.{0}} :
    IsFinitaryProperty P ↔
      IsSetFnProperty P ∧
        ∀ {J : Type} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ),
          P ℬ hℬ φ ↔
            ∀ (n : ℕ) (Q : MeasurablePartition ℬ n),
              P univ isSetAlgebra_univ (quotientSetFn φ Q) := by rfl

private lemma isClosedProperty_iff {P : SetFnProperty.{0}} :
    IsClosedProperty P ↔
      ∀ {J : Type} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) (n : ℕ) (Q : MeasurablePartition ℬ n),
        IsClosed {f : ↥ℬ → ℝ |
          P univ isSetAlgebra_univ
            (fun X : Set (Fin n) ↦ f ⟨⋃ i ∈ X, Q.parts i, Q.biUnion_mem hℬ X⟩)} := by rfl

private lemma isExtendableProperty_iff {P : SetFnProperty.{0}} :
    IsExtendableProperty P ↔
      ∀ {n : ℕ} {φ : Set (Fin n) → ℝ}, P univ isSetAlgebra_univ φ →
        ∀ {α : Type} [Fintype α] (A : Fin n → Set α),
          (∀ i, (A i).Nonempty) → Pairwise (Disjoint on A) → (⋃ i, A i) = univ →
          ∃ ψ : Set α → ℝ, P univ isSetAlgebra_univ ψ ∧
            ∀ S : Set (Fin n), ψ (⋃ i ∈ S, A i) = φ S := by rfl

private lemma isLiftableProperty_iff {P : SetFnProperty.{0}} :
    IsLiftableProperty P ↔
      ∀ {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂] {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ},
        P univ isSetAlgebra_univ φ₁ → P univ isSetAlgebra_univ φ₂ →
        ∃ φ : Set (S₁ × S₂) → ℝ, P univ isSetAlgebra_univ φ ∧ IsCoupling φ φ₁ φ₂ := by rfl

private lemma isBoundedProperty_iff {b : ℝ} {P : SetFnProperty.{0}} :
    IsBoundedProperty b P ↔
      0 ≤ b ∧ ∀ {J : Type} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ},
        P ℬ hℬ φ → ∀ A ∈ ℬ, |φ A| ≤ b := by rfl

private lemma isUniversalFor_iff {P : SetFnProperty.{0}} {J : Type} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} {F : Set J → ℝ} :
    IsUniversalFor P ℬ hℬ F ↔
      IsNormalized F ∧ P ℬ hℬ F ∧
        ∀ (n : ℕ), 0 < n → ∀ ψ : Set (Fin n) → ℝ,
          P univ isSetAlgebra_univ ψ → IsNormalized ψ →
          ∃ Q : MeasurablePartition ℬ n, quotientSetFn F Q = ψ := by rfl

end PropertyHelpers

/-! ### 1. Continuum Independent Family on $\mathbb{Z}$ -/

section IndependentFamily

/-- There exists a continuum-sized family `ℋ` of subsets of `ℤ` such that every finite pair of
disjoint subcollections `ℋ₁, ℋ₂ ⊆ ℋ` has nonempty Boolean atom
`(⋂ H ∈ ℋ₁, H) ∩ (⋂ H ∈ ℋ₂, Hᶜ)`. -/
theorem exists_continuum_independent_family_int :
    ∃ ℋ : Set (Set ℤ), Cardinal.mk ℋ = Cardinal.continuum ∧
      ∀ (ℋ₁ ℋ₂ : Finset (Set ℤ)), (ℋ₁ : Set (Set ℤ)) ⊆ ℋ → (ℋ₂ : Set (Set ℤ)) ⊆ ℋ →
        Disjoint ℋ₁ ℋ₂ → ((⋂ H ∈ ℋ₁, H) ∩ (⋂ H ∈ ℋ₂, Hᶜ)).Nonempty := by
  classical
  obtain ⟨I, E, hI, hE⟩ := Filter.exists_isIndependentSetFamily_continuum_nat
  let E' : I → Set ℤ := fun i ↦ Equiv.intEquivNat ⁻¹' E i
  have hE' : Filter.IsIndependentSetFamily E' :=
    Filter.isIndependentSetFamily_preimage_of_surjective hE Equiv.intEquivNat.surjective
  have hweak : Filter.IsWeaklyIndependentSetFamily E' := hE'.isWeaklyIndependentSetFamily
  have hcard : #(Set.range E') = 𝔠 := by
    have h1 := Cardinal.mk_range_eq_of_injective hweak.injective
    simpa [Cardinal.lift_id] using h1.trans (by simpa using hI)
  refine ⟨Set.range E', hcard, ?_⟩
  intro ℋ₁ ℋ₂ h₁ h₂ hdisj
  let K₁ := ℋ₁.preimage E' hweak.injective.injOn
  let K₂ := ℋ₂.preimage E' hweak.injective.injOn
  have hKdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_preimage.mp hi₁) (Finset.mem_preimage.mp hi₂)
  obtain ⟨z, hz⟩ := hweak K₁ K₂ hKdisj
  rw [Filter.mem_booleanAtom_iff] at hz
  refine ⟨z, Set.mem_iInter₂.mpr fun H hH ↦ ?_, Set.mem_iInter₂.mpr fun H hH ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := h₁ hH
    exact hz.1 i (Finset.mem_preimage.mpr hH)
  · obtain ⟨j, rfl⟩ := h₂ hH
    exact hz.2 j (Finset.mem_preimage.mpr hH)

private lemma exists_inj_weaklyIndependent_int {ι : Type} (hι : #ι ≤ 𝔠) :
    ∃ H : ι → Set ℤ, Function.Injective H ∧ Filter.IsWeaklyIndependentSetFamily H := by
  classical
  obtain ⟨ℋ, hℋ_card, hℋ_ind⟩ := exists_continuum_independent_family_int
  have hle : #ι ≤ #↥ℋ := hℋ_card.symm ▸ hι
  obtain ⟨f⟩ := (Cardinal.le_def ι ↥ℋ).mp hle
  refine ⟨fun i ↦ (f i).1, fun i j hij ↦ f.injective (Subtype.ext hij), fun Kpos Kneg hdisj ↦ ?_⟩
  let ℋ₁ := Kpos.image (fun i ↦ (f i).1)
  let ℋ₂ := Kneg.image (fun i ↦ (f i).1)
  have hsub₁ : (ℋ₁ : Set (Set ℤ)) ⊆ ℋ := by
    intro S hS
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS) with ⟨i, -, rfl⟩
    exact (f i).2
  have hsub₂ : (ℋ₂ : Set (Set ℤ)) ⊆ ℋ := by
    intro S hS
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS) with ⟨j, -, rfl⟩
    exact (f j).2
  have hdisj' : Disjoint ℋ₁ ℋ₂ := Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
    rcases Finset.mem_image.mp hS₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨j, hj, hij⟩
    have hij' : i = j := f.injective (Subtype.ext hij.symm)
    exact Finset.disjoint_left.mp hdisj hi (hij' ▸ hj)
  obtain ⟨z, hz₁, hz₂⟩ := hℋ_ind ℋ₁ ℋ₂ hsub₁ hsub₂ hdisj'
  refine ⟨z, Filter.mem_booleanAtom_iff.mpr ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
  · exact Set.mem_iInter₂.mp hz₁ (f i).1 (Finset.mem_image_of_mem _ hi)
  · exact Set.mem_iInter₂.mp hz₂ (f j).1 (Finset.mem_image_of_mem _ hj)

end IndependentFamily

/-! ### 2. Multi-Coupling Liftability -/

section MultiCoupling

private lemma isSetFn_pullback {P : SetFnProperty.{0}} (hset : IsSetFnProperty P)
    {S T : Type} (e : S ≃ T) {ψ : Set T → ℝ} (hψ : P univ isSetAlgebra_univ ψ) :
    P univ isSetAlgebra_univ (fun Z ↦ ψ (e '' Z)) :=
  (isSetFnProperty_iff.mp hset isSetAlgebra_univ isSetAlgebra_univ
    (isIsoSetFn_iff.mpr ⟨e, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ rfl⟩)).mpr hψ

private lemma exists_isMultiCoupling_succ {P : SetFnProperty.{0}} (hset : IsSetFnProperty P)
    (hlift : IsLiftableProperty P) :
    ∀ (m : ℕ) (S : Fin (m + 1) → Type) [∀ i, Finite (S i)]
      (φs : ∀ i, Set (S i) → ℝ), (∀ i, P univ isSetAlgebra_univ (φs i)) →
      ∃ φ : Set (∀ i, S i) → ℝ,
        P univ isSetAlgebra_univ φ ∧ IsMultiCoupling (fun _ ↦ univ) φ φs
  | 0, S, _, φs, hφs => by
    let e : (∀ i : Fin 1, S i) ≃ S 0 :=
      { toFun := fun x ↦ x 0
        invFun := fun y i ↦ cast (congrArg S (Fin.ext (by omega))) y
        left_inv := fun x ↦ funext fun i ↦ by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
        right_inv := fun _ ↦ rfl }
    let φ : Set (∀ i : Fin 1, S i) → ℝ := fun Z ↦ φs 0 (e '' Z)
    refine ⟨φ, isSetFn_pullback hset e (hφs 0), isMultiCoupling_iff.mpr fun i X _ ↦ ?_⟩
    have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    have himg : e '' {x : ∀ j : Fin 1, S j | x 0 ∈ X} = X := by
      ext y; simp only [mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
      simpa [e] using hy
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj ↦ (Finset.ne_of_mem_erase hj) (Fin.ext (by omega))
    rw [show φ {x | x 0 ∈ X} = φs 0 (e '' {x | x 0 ∈ X}) from rfl, himg, herase,
      Finset.prod_empty, mul_one]
  | m + 1, S, _, φs, hφs => by
    let S' : Fin (m + 1) → Type := fun i ↦ S i.castSucc
    let φs' : ∀ i, Set (S' i) → ℝ := fun i ↦ φs i.castSucc
    obtain ⟨ψ, hψP, hψc⟩ :=
      exists_isMultiCoupling_succ hset hlift m S' φs' (fun i ↦ hφs i.castSucc)
    let _ : Fintype (∀ i, S' i) := Fintype.ofFinite _
    let _ : Fintype (S (Fin.last (m + 1))) := Fintype.ofFinite _
    obtain ⟨χ, hχP, hχc⟩ := isLiftableProperty_iff.mp hlift hψP (hφs (Fin.last (m + 1)))
    let e : (∀ i : Fin (m + 2), S i) ≃ (∀ i, S' i) × S (Fin.last (m + 1)) :=
      (Fin.snocEquiv S).symm.trans (Equiv.prodComm _ _)
    let φ : Set (∀ i : Fin (m + 2), S i) → ℝ := fun Z ↦ χ (e '' Z)
    refine ⟨φ, isSetFn_pullback hset e hχP, isMultiCoupling_iff.mpr fun i X _ ↦ ?_⟩
    have hψ_univ : ψ univ = ∏ j : Fin (m + 1), φs' j univ := by
      have h0 := (isMultiCoupling_iff.mp hψc) 0 univ trivial
      rw [show ({x : ∀ i : Fin (m + 1), S' i | x 0 ∈ univ} : Set _) = univ by ext; simp] at h0
      rw [h0, Finset.mul_prod_erase Finset.univ (fun j ↦ φs' j univ) (Finset.mem_univ 0)]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · have himg : e '' {x : ∀ j, S j | x i'.castSucc ∈ X} =
          {y : ∀ j, S' j | y i' ∈ X} ×ˢ univ := by
        ext ⟨y, z⟩; rw [Equiv.image_eq_preimage_symm]; simp [e, S', Fin.snoc_castSucc]
      have hc := (isCoupling_iff.mp hχc).1 {y | y i' ∈ X}
      have hsub := (isMultiCoupling_iff.mp hψc) i' X trivial
      have hprod :
          (∏ j ∈ Finset.univ.erase i', φs j.castSucc univ) * φs (Fin.last (m + 1)) univ =
            ∏ j ∈ Finset.univ.erase i'.castSucc, φs j univ := by
        have hmem : Fin.last (m + 1) ∈ Finset.univ.erase i'.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i').symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ (fun j ↦ φs j univ) hmem, mul_comm]
        congr 1
        refine Finset.prod_nbij Fin.castSucc
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨Fin.castSucc_ne_last j, Finset.mem_erase.mpr
              ⟨(Fin.castSucc_injective (m + 1)).ne (Finset.ne_of_mem_erase hj),
                Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
          (fun j hj ↦ by
            have hj1 := Finset.ne_of_mem_erase hj
            have hj2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
            · exact ⟨j', Finset.mem_coe.mpr (Finset.mem_erase.mpr
                ⟨fun h ↦ hj2 (congrArg Fin.castSucc h), Finset.mem_univ _⟩), rfl⟩
            · exact absurd rfl hj1)
          (fun _ _ ↦ rfl)
      rw [show φ {x | x i'.castSucc ∈ X} = χ (e '' {x | x i'.castSucc ∈ X}) from rfl,
        himg, hc, hsub, mul_assoc, hprod]
    · have himg : e '' {x : ∀ j, S j | x (Fin.last (m + 1)) ∈ X} = univ ×ˢ X := by
        ext ⟨y, z⟩; rw [Equiv.image_eq_preimage_symm]; simp [e, Fin.snoc_last]
      have hc := (isCoupling_iff.mp hχc).2 X
      have hprod : ∏ j ∈ Finset.univ.erase (Fin.last (m + 1)), φs j univ =
          ∏ j : Fin (m + 1), φs' j univ := by
        symm
        refine Finset.prod_nbij Fin.castSucc
          (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
          (fun j hj ↦ by
            have hj1 := Finset.ne_of_mem_erase (Finset.mem_coe.mp hj)
            rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
            · exact ⟨j', Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
            · exact absurd rfl hj1)
          (fun _ _ ↦ rfl)
      rw [show φ {x | x (Fin.last (m + 1)) ∈ X} =
          χ (e '' {x | x (Fin.last (m + 1)) ∈ X}) from rfl,
        himg, hc, hψ_univ, mul_comm, hprod]

/-- Any isomorphism-invariant, liftable property of set functions extends to arbitrary finite
multi-couplings of length `k ≥ 1`. -/
theorem exists_isMultiCoupling_of_isLiftableProperty {P : SetFnProperty.{0}}
    (hset : IsSetFnProperty P) (hlift : IsLiftableProperty P)
    {k : ℕ} (hk : 0 < k) (S : Fin k → Type) [∀ i, Finite (S i)]
    (φs : ∀ i, Set (S i) → ℝ) (hφs : ∀ i, P univ isSetAlgebra_univ (φs i)) :
    ∃ φ : Set (∀ i, S i) → ℝ,
      P univ isSetAlgebra_univ φ ∧ IsMultiCoupling (fun _ ↦ univ) φ φs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact exists_isMultiCoupling_succ hset hlift m S φs hφs

end MultiCoupling

/-! ### 3. Existence of Universal Set Functions on $(\mathbb{Z}, 2^{\mathbb{Z}})$ -/

section UniversalExistence

private abbrev UniversalIdx (P : SetFnProperty.{0}) : Type :=
  Σ d : ℕ, {φ : Set (Fin (2 ^ d)) → ℝ // P univ isSetAlgebra_univ φ ∧ IsNormalized φ}

private noncomputable def subsetEquivFin (d : ℕ) : Finset (Fin d) ≃ Fin (2 ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

private lemma exists_extend_to_two_pow {P : SetFnProperty.{0}} (hext : IsExtendableProperty P)
    {n : ℕ} (hn : 0 < n) {ψ : Set (Fin n) → ℝ} (hψP : P univ isSetAlgebra_univ ψ)
    (hψnorm : IsNormalized ψ) :
    ∃ (φ : Set (Fin (2 ^ n)) → ℝ) (B : Fin n → Set (Fin (2 ^ n))),
      P univ isSetAlgebra_univ φ ∧ IsNormalized φ ∧
        (∀ i, (B i).Nonempty) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = univ ∧
        ∀ S : Set (Fin n), φ (⋃ i ∈ S, B i) = ψ S := by
  let π : Fin (2 ^ n) → Fin n := fun j ↦ ⟨min j.val (n - 1), by omega⟩
  let B : Fin n → Set (Fin (2 ^ n)) := fun i ↦ π ⁻¹' {i}
  have hBne : ∀ i, (B i).Nonempty := fun i ↦ by
    have hlt : i.val < 2 ^ n := lt_of_lt_of_le i.isLt (Nat.le_of_lt Nat.lt_two_pow_self)
    refine ⟨⟨i.val, hlt⟩, ?_⟩
    simp only [B, mem_preimage, mem_singleton_iff, π]; ext; dsimp only; omega
  have hBdisj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    exact hij ((mem_singleton_iff.mp hxi).symm.trans (mem_singleton_iff.mp hxj))
  have hBun : (⋃ i, B i) = univ := by
    ext x; simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true, B]
    exact ⟨π x, rfl⟩
  obtain ⟨φ, hφP, hφeq⟩ := (isExtendableProperty_iff.mp hext) hψP B hBne hBdisj hBun
  have hφnorm : IsNormalized φ := by
    rw [isNormalized_iff]
    have h1 := hφeq univ
    rw [show (⋃ i ∈ (univ : Set (Fin n)), B i) = univ by simpa using hBun] at h1
    exact h1.trans (isNormalized_iff.mp hψnorm)
  exact ⟨φ, B, hφP, hφnorm, hBne, hBdisj, hBun, hφeq⟩

private lemma card_sigma_two_pow_le_continuum (P : SetFnProperty.{0}) :
    #(Σ p : UniversalIdx P, Fin p.1) ≤ 𝔠 := by
  have hfib : ∀ d : ℕ,
      #{φ : Set (Fin (2 ^ d)) → ℝ // P univ isSetAlgebra_univ φ ∧ IsNormalized φ} ≤ 𝔠 :=
    fun d ↦ (Cardinal.mk_subtype_le _).trans <| by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real,
        Cardinal.mk_fintype, Fintype.card_set, Fintype.card_fin, Cardinal.power_natCast]
      exact Cardinal.power_nat_le Cardinal.aleph0_le_continuum
  have hIdx : #(UniversalIdx P) ≤ 𝔠 := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ ↦ 𝔠) hfib).trans ?_
    rw [Cardinal.sum_const', Cardinal.mk_nat, Cardinal.aleph0_mul_continuum]
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ ↦ ℵ₀) fun p ↦ by
    rw [Cardinal.mk_fintype, Fintype.card_fin]; exact Cardinal.natCast_le_aleph0).trans ?_
  rw [Cardinal.sum_const', Cardinal.continuum_mul_aleph0.symm]
  exact mul_le_mul' hIdx le_rfl

private lemma atom_mem_iff {Idx : Type} (deg : Idx → ℕ) (H : (Σ p : Idx, Fin (deg p)) → Set ℤ)
    (p : Idx) (a : Fin (2 ^ deg p)) (z : ℤ)
    [DecidablePred fun i : Fin (deg p) ↦ z ∈ H ⟨p, i⟩] :
    z ∈ Filter.booleanAtom (fun i : Fin (deg p) ↦ H ⟨p, i⟩) ((subsetEquivFin (deg p)).symm a)
      (Finset.univ \ (subsetEquivFin (deg p)).symm a) ↔
      a = subsetEquivFin (deg p) (Finset.univ.filter fun i : Fin (deg p) ↦ z ∈ H ⟨p, i⟩) := by
  rw [Filter.mem_booleanAtom_iff]
  constructor
  · intro ⟨hpos, hneg⟩
    refine (subsetEquivFin (deg p)).symm_apply_eq.mp ?_
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ hpos i hi, fun hz ↦ ?_⟩
    by_contra hni; exact hneg i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩) hz
  · intro ha; subst ha
    simp only [Equiv.symm_apply_apply, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_filter]
    exact ⟨fun _ h ↦ h, fun _ hni ↦ hni⟩

private lemma jointAtom_nonempty {Idx : Type} (deg : Idx → ℕ)
    {H : (Σ p : Idx, Fin (deg p)) → Set ℤ}
    (hH : Filter.IsWeaklyIndependentSetFamily H)
    {k : ℕ} {q : Fin k → Idx} (hq : Function.Injective q)
    (a : ∀ r : Fin k, Fin (2 ^ deg (q r))) :
    (⋂ r : Fin k, Filter.booleanAtom (fun i : Fin (deg (q r)) ↦ H ⟨q r, i⟩)
      ((subsetEquivFin (deg (q r))).symm (a r))
      (Finset.univ \ (subsetEquivFin (deg (q r))).symm (a r))).Nonempty := by
  classical
  let emb (r : Fin k) : Fin (deg (q r)) ↪ (Σ p : Idx, Fin (deg p)) :=
    ⟨fun i ↦ ⟨q r, i⟩, fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2⟩
  let Kpos : Finset (Σ p : Idx, Fin (deg p)) :=
    Finset.univ.biUnion fun r ↦ ((subsetEquivFin (deg (q r))).symm (a r)).map (emb r)
  let Kneg : Finset (Σ p : Idx, Fin (deg p)) :=
    Finset.univ.biUnion fun r ↦
      (Finset.univ \ (subsetEquivFin (deg (q r))).symm (a r)).map (emb r)
  have hdisj : Disjoint Kpos Kneg := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases Finset.mem_biUnion.mp hx₁ with ⟨r₁, -, hr₁⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨r₂, -, hr₂⟩
    rcases Finset.mem_map.mp hr₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hr₂ with ⟨i₂, hi₂, heq⟩
    have hqeq : q r₂ = q r₁ := (Sigma.ext_iff.mp heq).1
    have hr : r₂ = r₁ := hq hqeq; subst hr
    have hieq : i₂ ≍ i₁ := (Sigma.ext_iff.mp heq).2
    have hi : i₂ = i₁ := eq_of_heq hieq; subst hi
    exact (Finset.mem_sdiff.mp hi₂).2 hi₁
  obtain ⟨z, hz⟩ := hH Kpos Kneg hdisj
  rw [Filter.mem_booleanAtom_iff] at hz
  refine ⟨z, Set.mem_iInter.mpr fun r ↦
      Filter.mem_booleanAtom_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · exact hz.1 ⟨q r, i⟩
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩)
  · exact hz.2 ⟨q r, i⟩
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩)

/-- **Universal Set-Function Existence Theorem**: if `P` is a finitary, closed, extendable,
liftable, and `b`-bounded (`1 ≤ b`) property of set functions admitting at least one normalized
finite witness (`n > 0`), then there exists a universal function `F : Set ℤ → ℝ` for `P` on
`(ℤ, univ)`. -/
theorem exists_universal_setFn_on_int {P : SetFnProperty.{0}} {b : ℝ} (hb : 1 ≤ b)
    (hfin : IsFinitaryProperty P) (hclo : IsClosedProperty P) (hext : IsExtendableProperty P)
    (hlift : IsLiftableProperty P) (hbdd : IsBoundedProperty b P)
    (hnonempty : ∃ n : ℕ, 0 < n ∧
      ∃ φ : Set (Fin n) → ℝ, P univ isSetAlgebra_univ φ ∧ IsNormalized φ) :
    ∃ F : Set ℤ → ℝ, IsUniversalFor P univ isSetAlgebra_univ F := by
  classical
  obtain ⟨H, _, hH_weak⟩ := exists_inj_weaklyIndependent_int (card_sigma_two_pow_le_continuum P)
  let code (p : UniversalIdx P) (z : ℤ) : Fin (2 ^ p.1) :=
    subsetEquivFin p.1 (Finset.univ.filter (fun i : Fin p.1 ↦ z ∈ H ⟨p, i⟩))
  let atom (p : UniversalIdx P) (a : Fin (2 ^ p.1)) : Set ℤ :=
    Filter.booleanAtom (fun i : Fin p.1 ↦ H ⟨p, i⟩) ((subsetEquivFin p.1).symm a)
      (Finset.univ \ (subsetEquivFin p.1).symm a)
  have hatom_iff : ∀ p a z, z ∈ atom p a ↔ a = code p z :=
    fun p a z ↦ atom_mem_iff Sigma.fst H p a z
  have hatom_union : ∀ p, (⋃ a : Fin (2 ^ p.1), atom p a) = univ := fun p ↦ by
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨code p z, (hatom_iff p (code p z) z).mpr rfl⟩⟩
  obtain ⟨n₀, hn₀, φ₀, hφ₀P, hφ₀norm⟩ := hnonempty
  obtain ⟨φ₀', _, hφ₀'P, hφ₀'norm, _⟩ := exists_extend_to_two_pow hext hn₀ hφ₀P hφ₀norm
  let p₀ : UniversalIdx P := ⟨n₀, ⟨φ₀', hφ₀'P, hφ₀'norm⟩⟩
  let K : Set (Set ℤ → ℝ) := {f | ∀ X : Set ℤ, f X ∈ Icc (-b) b}
  have hK : IsCompact K := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  let Cond := (Σ n : ℕ, MeasurablePartition (univ : Set (Set ℤ)) n) ⊕
    (Σ p : UniversalIdx P, Set (Fin (2 ^ p.1)))
  let res : (Set ℤ → ℝ) → (↥(univ : Set (Set ℤ)) → ℝ) := fun f X ↦ f X.1
  have hres : Continuous res := continuous_pi fun X ↦ continuous_apply X.1
  let C : Cond → Set (Set ℤ → ℝ)
    | .inl ⟨_, Q⟩ => {f | P univ isSetAlgebra_univ (quotientSetFn f Q)}
    | .inr ⟨p, A⟩ => {f | f (⋃ a ∈ A, atom p a) = p.2.1 A}
  have hC_cl : ∀ c, IsClosed (C c)
    | .inl ⟨n, Q⟩ => by
      simpa only [C, quotientSetFn_def, res, Set.preimage_ofPred_eq] using
        (isClosedProperty_iff.mp hclo univ isSetAlgebra_univ n Q).preimage hres
    | .inr ⟨p, A⟩ => isClosed_eq (continuous_apply _) continuous_const
  have h0b : (0 : ℝ) ≤ b := le_trans zero_le_one hb
  have hfin_inter : ∀ u : Finset Cond, (K ∩ ⋂ c ∈ u, C c).Nonempty := fun u ↦ by
    let ps_raw : Finset (UniversalIdx P) :=
      u.biUnion fun c ↦ match c with | .inl _ => ∅ | .inr ⟨p, _⟩ => {p}
    let ps : Finset (UniversalIdx P) := insert p₀ ps_raw
    let k := ps.card
    have hk : 0 < k := Finset.card_pos.mpr ⟨p₀, Finset.mem_insert_self _ _⟩
    let eq_ps : Fin k ≃ ↥ps := ps.equivFin.symm
    let q : Fin k → UniversalIdx P := fun r ↦ (eq_ps r).1
    have hq : Function.Injective q := fun r₁ r₂ h ↦ eq_ps.injective (Subtype.ext h)
    let S : Fin k → Type := fun r ↦ Fin (2 ^ (q r).1)
    let φs : ∀ r, Set (S r) → ℝ := fun r ↦ (q r).2.1
    obtain ⟨φ_prod, hφprod_P, hφprod_mc⟩ := exists_isMultiCoupling_of_isLiftableProperty
      ((isFinitaryProperty_iff.mp hfin).1) hlift hk S φs (fun r ↦ (q r).2.2.1)
    let J_prod := ∀ r : Fin k, S r; let N := Fintype.card J_prod
    let e_J : J_prod ≃ Fin N := Fintype.equivFin J_prod
    let φ₁ : Set (Fin N) → ℝ := fun T ↦ φ_prod (e_J.symm '' T)
    have hφ₁P : P univ isSetAlgebra_univ φ₁ :=
      isSetFn_pullback ((isFinitaryProperty_iff.mp hfin).1) e_J.symm hφprod_P
    let qparts := u.biUnion fun c ↦ match c with | .inl qpart => {qpart} | .inr _ => ∅
    let k' := qparts.card; let eq_q : Fin k' ≃ ↥qparts := qparts.equivFin.symm
    let l : Fin k' → (Σ n : ℕ, MeasurablePartition (univ : Set (Set ℤ)) n) := fun t ↦ (eq_q t).1
    let Comb := ∀ t : Fin k', Fin (l t).1
    let jointAtom (x : J_prod) : Set ℤ := ⋂ r : Fin k, atom (q r) (x r)
    have hjoint_ne : ∀ x : J_prod, (jointAtom x).Nonempty := fun x ↦
      jointAtom_nonempty Sigma.fst hH_weak hq x
    let α := {p : J_prod × Comb // (jointAtom p.1 ∩ ⋂ t : Fin k', (l t).2.parts (p.2 t)).Nonempty}
    let R : α → Set ℤ := fun p ↦ jointAtom p.1.1 ∩ ⋂ t : Fin k', (l t).2.parts (p.1.2 t)
    have hRne : ∀ p : α, (R p).Nonempty := fun p ↦ p.2
    have hRdisj : Pairwise (Disjoint on R) := fun p₁ p₂ hp ↦
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        apply hp; ext1
        refine Prod.ext (funext fun r ↦ ?_) (funext fun t ↦ ?_)
        · exact ((hatom_iff (q r) (p₁.1.1 r) z).mp (Set.mem_iInter.mp hz₁.1 r)).trans
            ((hatom_iff (q r) (p₂.1.1 r) z).mp (Set.mem_iInter.mp hz₂.1 r)).symm
        · have ht₁ := Set.mem_iInter.mp hz₁.2 t; have ht₂ := Set.mem_iInter.mp hz₂.2 t
          by_contra hne; exact ((l t).2.pairwiseDisjoint hne).le_bot ⟨ht₁, ht₂⟩
    have hRun : (⋃ p : α, R p) = univ := by
      ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      let x : J_prod := fun r ↦ code (q r) z
      have hx : z ∈ jointAtom x := Set.mem_iInter.mpr fun r ↦ (hatom_iff (q r) (x r) z).mpr rfl
      choose y hy using fun t : Fin k' ↦
        Set.mem_iUnion.mp ((l t).2.iUnion_eq ▸ mem_univ z)
      exact mem_iUnion.mpr ⟨⟨(x, y), ⟨z, hx, Set.mem_iInter.mpr hy⟩⟩,
        ⟨hx, Set.mem_iInter.mpr hy⟩⟩
    let B : Fin N → Set α := fun i ↦ {p : α | e_J p.1.1 = i}
    have hBne : ∀ i : Fin N, (B i).Nonempty := fun i ↦ by
      obtain ⟨z, hz⟩ := hjoint_ne (e_J.symm i)
      choose y hy using fun t : Fin k' ↦
        Set.mem_iUnion.mp ((l t).2.iUnion_eq ▸ mem_univ z)
      exact ⟨⟨(e_J.symm i, y), ⟨z, hz, Set.mem_iInter.mpr hy⟩⟩, by simp [B]⟩
    have hBdisj : Pairwise (Disjoint on B) := fun i j hij ↦
      Set.disjoint_left.mpr fun p hpi hpj ↦ hij (hpi.symm.trans hpj)
    have hBun : (⋃ i : Fin N, B i) = univ := by
      ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨e_J p.1.1, rfl⟩⟩
    obtain ⟨ψ, hψP, hψeq⟩ := (isExtendableProperty_iff.mp hext) hφ₁P B hBne hBdisj hBun
    let F' : Set ℤ → ℝ :=
      fun X ↦ if (∃ T : Set α, X = ⋃ p ∈ T, R p) then ψ {p : α | (R p ∩ X).Nonempty} else 0
    have hF'_eq : ∀ T : Set α, F' (⋃ p ∈ T, R p) = ψ T := fun T ↦ by
      dsimp only [F']; split_ifs with hT
      · congr 1; ext p; refine ⟨fun ⟨z, hzp, hzT⟩ ↦ ?_, fun hpT ↦ ?_⟩
        · rcases Set.mem_iUnion₂.mp hzT with ⟨p', hp', hzp'⟩
          have hpp' : p = p' := by by_contra hne; exact (hRdisj hne).le_bot ⟨hzp, hzp'⟩
          exact hpp' ▸ hp'
        · obtain ⟨z, hz⟩ := hRne p; exact ⟨z, hz, Set.mem_biUnion hpT hz⟩
      · exact absurd ⟨T, rfl⟩ hT
    refine ⟨F', ⟨fun X ↦ ?_, ?_⟩⟩
    · dsimp only [F']; split_ifs
      · exact abs_le.mp ((isBoundedProperty_iff.mp hbdd).2 univ isSetAlgebra_univ hψP _ trivial)
      · exact ⟨neg_nonpos.mpr h0b, h0b⟩
    · refine mem_iInter₂.mpr fun c hc ↦ ?_
      cases c with
      | inl qpart =>
        have hmem_q : qpart ∈ qparts :=
          Finset.mem_biUnion.mpr ⟨.inl qpart, hc, Finset.mem_singleton_self _⟩
        obtain ⟨t, ht⟩ := eq_q.surjective ⟨qpart, hmem_q⟩
        have hlt : l t = qpart := congrArg Subtype.val ht
        let Qα : MeasurablePartition (univ : Set (Set α)) (l t).1 :=
          ⟨fun j ↦ {p : α | p.1.2 t = j}, fun _ ↦ trivial,
            fun j₁ j₂ hj ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hj (hp₁.symm.trans hp₂),
            by ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨p.1.2 t, rfl⟩⟩⟩
        have hquot_eq : quotientSetFn F' (l t).2 = quotientSetFn ψ Qα := by
          ext S_sub; rw [quotientSetFn_apply, quotientSetFn_apply]
          have hset_eq : (⋃ j ∈ S_sub, (l t).2.parts j) =
              ⋃ p ∈ (⋃ j ∈ S_sub, Qα.parts j), R p := by
            ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
            · obtain ⟨p, hzp⟩ := mem_iUnion.mp (hRun ▸ trivial : z ∈ ⋃ p : α, R p)
              rcases mem_iUnion₂.mp hz with ⟨j, hjS, hzj⟩
              have hjt : p.1.2 t = j := by
                have hzlt := Set.mem_iInter.mp hzp.2 t
                by_contra hne; exact ((l t).2.pairwiseDisjoint hne).le_bot ⟨hzlt, hzj⟩
              exact mem_iUnion₂.mpr ⟨p, mem_iUnion₂.mpr ⟨j, hjS, hjt⟩, hzp⟩
            · rcases mem_iUnion₂.mp hz with ⟨p, hp, hzp⟩
              rcases mem_iUnion₂.mp hp with ⟨j, hjS, hjp⟩
              have hzlt := Set.mem_iInter.mp hzp.2 t
              rw [show p.1.2 t = j from hjp] at hzlt
              exact mem_iUnion₂.mpr ⟨j, hjS, hzlt⟩
          rw [hset_eq, hF'_eq]
        have hP_lt : P univ isSetAlgebra_univ (quotientSetFn F' (l t).2) := by
          rw [hquot_eq]
          exact (((isFinitaryProperty_iff.mp hfin).2 univ isSetAlgebra_univ ψ).mp hψP) _ Qα
        change P univ isSetAlgebra_univ (quotientSetFn F' qpart.2); exact hlt ▸ hP_lt
      | inr pA =>
        rcases pA with ⟨p, A⟩
        have hmem_ps : p ∈ ps := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨.inr ⟨p, A⟩, hc, Finset.mem_singleton_self _⟩)
        obtain ⟨r, hr⟩ := eq_ps.surjective ⟨p, hmem_ps⟩
        have hqr : q r = p := congrArg Subtype.val hr; subst hqr
        let T₁ : Set J_prod := {x : J_prod | x r ∈ A}
        have hX_eq : (⋃ a ∈ A, atom (q r) a) = ⋃ u ∈ (e_J '' T₁), ⋃ p' ∈ B u, R p' := by
          ext z; constructor
          · intro hz; rcases mem_iUnion₂.mp hz with ⟨a, haA, hza⟩
            obtain ⟨p', hzp'⟩ := mem_iUnion.mp (hRun ▸ trivial : z ∈ ⋃ p' : α, R p')
            have hpr : p'.1.1 r = a :=
              ((hatom_iff (q r) (p'.1.1 r) z).mp (Set.mem_iInter.mp hzp'.1 r)).trans
                ((hatom_iff (q r) a z).mp hza).symm
            have hp'T : p'.1.1 ∈ T₁ := show p'.1.1 r ∈ A from hpr ▸ haA
            exact mem_iUnion₂.mpr
              ⟨e_J p'.1.1, ⟨p'.1.1, hp'T, rfl⟩, mem_iUnion₂.mpr ⟨p', rfl, hzp'⟩⟩
          · intro hz; rcases mem_iUnion₂.mp hz with ⟨u, ⟨x, hx, rfl⟩, hz'⟩
            rcases mem_iUnion₂.mp hz' with ⟨p', hp', hzp'⟩
            have hpx : p'.1.1 = x := e_J.injective hp'
            exact mem_iUnion₂.mpr ⟨x r, hx, by simpa [hpx] using Set.mem_iInter.mp hzp'.1 r⟩
        have hbi : (⋃ u ∈ (e_J '' T₁), ⋃ p' ∈ B u, R p') =
            ⋃ p' ∈ (⋃ u ∈ (e_J '' T₁), B u), R p' := by ext z; simp [mem_iUnion]
        change F' (⋃ a ∈ A, atom (q r) a) = (q r).2.1 A
        rw [hX_eq, hbi, hF'_eq, hψeq (e_J '' T₁)]
        have himg_eq : e_J.symm '' (e_J '' T₁) = T₁ := by ext x; simp
        dsimp only [φ₁]; rw [himg_eq]
        have hmc := (isMultiCoupling_iff.mp hφprod_mc) r A trivial
        have hprod1 : (∏ j ∈ Finset.univ.erase r, φs j univ) = 1 :=
          Finset.prod_eq_one fun j _ ↦ isNormalized_iff.mp (q j).2.2.2
        simpa [T₁, φs, hprod1] using hmc
  obtain ⟨F₀, -, hF₀⟩ := hK.inter_iInter_nonempty C hC_cl hfin_inter
  have hF₀P : P univ isSetAlgebra_univ F₀ :=
    ((isFinitaryProperty_iff.mp hfin).2 univ isSetAlgebra_univ F₀).mpr fun n Q ↦
      mem_iInter.mp hF₀ (.inl ⟨n, Q⟩)
  have hF₀norm : IsNormalized F₀ := by
    rw [isNormalized_iff]
    have h1 := mem_iInter.mp hF₀ (.inr ⟨p₀, univ⟩)
    change F₀ (⋃ a ∈ (univ : Set (Fin (2 ^ p₀.1))), atom p₀ a) = p₀.2.1 univ at h1
    have hu_eq : (⋃ a ∈ (univ : Set (Fin (2 ^ p₀.1))), atom p₀ a) = univ := by
      simpa using hatom_union p₀
    rw [hu_eq] at h1; exact h1.trans (isNormalized_iff.mp p₀.2.2.2)
  refine ⟨F₀, isUniversalFor_iff.mpr ⟨hF₀norm, hF₀P, fun n hn ψ hψP hψnorm ↦ ?_⟩⟩
  obtain ⟨φ, B, hφP, hφnorm, _, hBdisj, hBun, hφeq⟩ :=
    exists_extend_to_two_pow hext hn hψP hψnorm
  let p : UniversalIdx P := ⟨n, ⟨φ, hφP, hφnorm⟩⟩
  let Q : MeasurablePartition (univ : Set (Set ℤ)) n :=
    ⟨fun i ↦ ⋃ a ∈ B i, atom p a, fun _ ↦ trivial,
      fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
        rcases mem_iUnion₂.mp hzi with ⟨a, ha, hza⟩; rcases mem_iUnion₂.mp hzj with ⟨b, hb, hzb⟩
        have hab : a = b := ((hatom_iff p a z).mp hza).trans ((hatom_iff p b z).mp hzb).symm
        exact (hBdisj hij).le_bot ⟨ha, hab ▸ hb⟩,
      by ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
         obtain ⟨a, hza⟩ := mem_iUnion.mp (hatom_union p ▸ trivial : z ∈ ⋃ a, atom p a)
         obtain ⟨i, hiB⟩ := mem_iUnion.mp (hBun ▸ trivial : a ∈ ⋃ i, B i)
         exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨a, hiB, hza⟩⟩⟩
  refine ⟨Q, ?_⟩
  ext S_sub; rw [quotientSetFn_apply]
  have hmem := mem_iInter.mp hF₀ (.inr ⟨p, ⋃ i ∈ S_sub, B i⟩)
  change F₀ (⋃ a ∈ (⋃ i ∈ S_sub, B i), atom p a) = p.2.1 (⋃ i ∈ S_sub, B i) at hmem
  have hu_eq : (⋃ i ∈ S_sub, Q.parts i) = ⋃ a ∈ (⋃ i ∈ S_sub, B i), atom p a := by
    ext z; simp [Q]
  rw [hu_eq, hmem]; exact hφeq S_sub

end UniversalExistence

/-! ### 4. Section 4 Boundary Counterexamples (`README.md#formalization-notes` Witnesses) -/

section BoundaryCounterexamples

/-- The identically zero set-function property `φ(A) = 0` for all `A ∈ ℬ`. -/
def zeroProp : SetFnProperty.{u} :=
  fun ℬ _ φ ↦ ∀ A ∈ ℬ, φ A = 0

lemma zeroProp_def {J : Type u} (ℬ : Set (Set J)) (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    zeroProp ℬ hℬ φ = (∀ A ∈ ℬ, φ A = 0) := by rfl

@[simp, grind =] lemma zeroProp_iff {J : Type u} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    {φ : Set J → ℝ} : zeroProp ℬ hℬ φ ↔ ∀ A ∈ ℬ, φ A = 0 := by rfl

private lemma isSetFnProperty_zeroProp : IsSetFnProperty zeroProp.{u} := by
  rw [isSetFnProperty_iff]
  intro J₁ J₂ ℬ₁ ℬ₂ _ _ φ₁ φ₂ hIso
  rcases isIsoSetFn_iff.mp hIso with ⟨f, hf₁, hf₂, hfeq⟩
  simp only [zeroProp_iff]
  refine ⟨fun h B hB ↦ ?_, fun h A hA ↦ ?_⟩
  · have heq := hfeq (f ⁻¹' B) (hf₁ B hB); rw [Equiv.image_preimage] at heq
    exact heq.trans (h (f ⁻¹' B) (hf₁ B hB))
  · exact (hfeq A hA).symm.trans (h (f '' A) (hf₂ A hA))

/-- Every universal function on `(J, ℬ)` for a finitary property `P` yields at least one
finite (`n > 0`) normalized witness in `P`, showing the non-vacuity hypothesis in
`exists_universal_setFn_on_int` is necessary as well as sufficient. -/
theorem universal_imp_exists_finite_normalized {P : SetFnProperty.{0}}
    (hfin : IsFinitaryProperty P) {J : Type} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} {F : Set J → ℝ} (huni : IsUniversalFor P ℬ hℬ F) :
    ∃ n : ℕ, 0 < n ∧ ∃ φ : Set (Fin n) → ℝ, P univ isSetAlgebra_univ φ ∧ IsNormalized φ := by
  obtain ⟨hFnorm, hFP, -⟩ := isUniversalFor_iff.mp huni
  let Q : MeasurablePartition ℬ 1 :=
    ⟨fun _ ↦ univ, fun _ ↦ hℬ.univ_mem, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by ext x; simp⟩
  have hQ_P : P univ isSetAlgebra_univ (quotientSetFn F Q) :=
    ((isFinitaryProperty_iff.mp hfin).2 ℬ hℬ F).mp hFP 1 Q
  have hQ_norm : IsNormalized (quotientSetFn F Q) := by
    rw [isNormalized_iff, quotientSetFn_univ]; exact isNormalized_iff.mp hFnorm
  exact ⟨1, zero_lt_one, quotientSetFn F Q, hQ_P, hQ_norm⟩

/-- `zeroProp` is finitary, closed, extendable, liftable, and `1`-bounded, yet admits no universal
function on `(ℤ, univ)` because it contains no normalized function. -/
theorem not_exists_universal_zeroProperty :
    IsFinitaryProperty zeroProp.{0} ∧ IsClosedProperty zeroProp.{0} ∧
      IsExtendableProperty zeroProp.{0} ∧ IsLiftableProperty zeroProp.{0} ∧
      IsBoundedProperty 1 zeroProp.{0} ∧
      ¬ ∃ F : Set ℤ → ℝ, IsUniversalFor zeroProp.{0} univ isSetAlgebra_univ F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isFinitaryProperty_iff.mpr ⟨isSetFnProperty_zeroProp, fun ℬ hℬ φ ↦ ?_⟩
    simp only [zeroProp_iff]
    refine ⟨fun h n Q X _ ↦ ?_, fun h A hA ↦ ?_⟩
    · rw [quotientSetFn_apply]
      exact h _ (Q.biUnion_mem hℬ X)
    let Q : MeasurablePartition ℬ 2 :=
      ⟨![A, Aᶜ], fun i ↦ by fin_cases i <;> simp [hA, hℬ.compl_mem hA],
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hij | exact disjoint_compl_right | exact disjoint_compl_left,
        by ext x; simp only [mem_iUnion, mem_univ, iff_true]; by_cases hx : x ∈ A
           exacts [⟨0, hx⟩, ⟨1, hx⟩]⟩
    simpa [Q] using h 2 Q {0} trivial
  · rw [isClosedProperty_iff]; intro J ℬ hℬ n Q
    have heq : {f : ↥ℬ → ℝ | zeroProp univ isSetAlgebra_univ
        (fun X : Set (Fin n) ↦ f ⟨⋃ i ∈ X, Q.parts i, Q.biUnion_mem hℬ X⟩)} =
        ⋂ X : Set (Fin n), {f : ↥ℬ → ℝ | f ⟨⋃ i ∈ X, Q.parts i, Q.biUnion_mem hℬ X⟩ = 0} := by
      ext f; simp [zeroProp_iff]
    rw [heq]; exact isClosed_iInter fun X ↦ isClosed_eq (continuous_apply _) continuous_const
  · rw [isExtendableProperty_iff]; intro n φ hφ α _ A _ _ _
    exact ⟨0, zeroProp_iff.mpr fun _ _ ↦ rfl, fun S ↦ (zeroProp_iff.mp hφ S trivial).symm⟩
  · rw [isLiftableProperty_iff]; intro S₁ S₂ _ _ φ₁ φ₂ h₁ h₂
    refine ⟨0, zeroProp_iff.mpr fun _ _ ↦ rfl, isCoupling_iff.mpr ⟨fun X₁ ↦ ?_, fun X₂ ↦ ?_⟩⟩
    · simp [zeroProp_iff.mp h₁ X₁ trivial]
    · simp [zeroProp_iff.mp h₂ X₂ trivial]
  · refine isBoundedProperty_iff.mpr ⟨zero_le_one, fun ℬ _ φ hφ A hA ↦ ?_⟩
    rw [zeroProp_iff.mp hφ A hA, abs_zero]; exact zero_le_one
  · rintro ⟨F, huni⟩; obtain ⟨hnorm, hzero, -⟩ := isUniversalFor_iff.mp huni
    have h1 := isNormalized_iff.mp hnorm; have h0 := zeroProp_iff.mp hzero univ trivial; linarith

/-- Without requiring nonempty parts `A i` in `IsExtendableProperty`, even on `n = 1` with `α =
Empty` and `A 0 = ∅`, no function `ψ : Set Empty → ℝ` can satisfy `ψ (⋃ i ∈ S, A i) = φ S` for
normalized `φ` with `φ ∅ = 0` and `φ univ = 1`. -/
theorem not_exists_extension_of_empty_part :
    let φ : Set (Fin 1) → ℝ := extremalCoverage univ
    let A : Fin 1 → Set Empty := fun _ ↦ ∅
    IsNormalized φ ∧ IsPolymatroidSetFn φ ∧ IsCoverageFn φ ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
      ¬ ∃ ψ : Set Empty → ℝ, ∀ S : Set (Fin 1), ψ (⋃ i ∈ S, A i) = φ S := by
  dsimp only
  refine ⟨isNormalized_extremalCoverage (⟨0, mem_univ 0⟩ : (univ : Set (Fin 1)).Nonempty),
    isKAlternating_two_iff_polymatroid.mp (isKAlternating_iff.mpr ⟨fun _ ↦ by
      rw [extremalCoverage_def]; split_ifs <;> norm_num, extremalCoverage_empty_right univ,
      satisfiesKAlt_extremalCoverage univ (by decide)⟩),
    isCoverageFn_extremalCoverage univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    by ext x; exact x.elim, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  have h0 := hψ ∅; have h1 := hψ univ
  rw [biUnion_empty, extremalCoverage_empty_right] at h0
  rw [show (⋃ i ∈ (univ : Set (Fin 1)), (∅ : Set Empty)) = ∅ by simp,
    extremalCoverage_of_nonempty ⟨0, mem_univ 0, mem_univ 0⟩] at h1
  linarith

/-- On `Fin 2`, `ψ₀ X = X.ncard / 2` and `ψ₁ X = 1` are both nonnegative, normalized, monotone,
and modular (hence submodular), yet cannot both be quotients of the same `F : Set ℤ → ℝ`. This
shows `φ ∅ = 0` is essential for universal normalized increasing submodular functions. -/
theorem not_exists_quotient_both_empty_zero_and_one :
    let ψ₀ : Set (Fin 2) → ℝ := fun X ↦ (X.ncard : ℝ) / 2
    let ψ₁ : Set (Fin 2) → ℝ := fun _ ↦ 1
    (∀ X, 0 ≤ ψ₀ X) ∧ IsNormalized ψ₀ ∧ Monotone ψ₀ ∧ IsModularSetFn ψ₀ ∧
    (∀ X, 0 ≤ ψ₁ X) ∧ IsNormalized ψ₁ ∧ Monotone ψ₁ ∧ IsModularSetFn ψ₁ ∧
    ¬ ∃ F : Set ℤ → ℝ,
      (∃ Q₀ : MeasurablePartition (univ : Set (Set ℤ)) 2, quotientSetFn F Q₀ = ψ₀) ∧
      (∃ Q₁ : MeasurablePartition (univ : Set (Set ℤ)) 2, quotientSetFn F Q₁ = ψ₁) := by
  dsimp only
  refine ⟨fun X ↦ by positivity, ?_, fun X Y hXY ↦ ?_, ?_, fun _ ↦ zero_le_one,
    isNormalized_iff.mpr rfl, fun _ _ _ ↦ le_rfl, isModularSetFn_iff.mpr fun _ _ ↦ rfl,
    fun ⟨F, ⟨Q₀, hQ₀⟩, ⟨Q₁, hQ₁⟩⟩ ↦ ?_⟩
  · rw [isNormalized_iff]; norm_num
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (ncard_le_ncard hXY Y.toFinite)) (by norm_num)
  · rw [isModularSetFn_iff]; intro X Y
    have hcard : ((X ∪ Y).ncard : ℝ) + ((X ∩ Y).ncard : ℝ) = (X.ncard : ℝ) + (Y.ncard : ℝ) := by
      exact_mod_cast ncard_union_add_ncard_inter X Y X.toFinite Y.toFinite
    linarith
  · have e0 : F ∅ = 0 := by have h := congrFun hQ₀ ∅; rw [quotientSetFn_empty] at h; simpa using h
    have e1 : F ∅ = 1 := by have h := congrFun hQ₁ ∅; rw [quotientSetFn_empty] at h; exact h
    linarith

end BoundaryCounterexamples

end Papers.arxiv_2411_02197
