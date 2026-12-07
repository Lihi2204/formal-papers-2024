module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# MacWilliams Equivalence Theorem for Linear Codes over Finite Fields

Formalizes Theorem 2.3 (Bogart–Goldberg–Gordon, Corollary 1; MacWilliams equivalence theorem) from
Section 2 of Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi (`arXiv:2403.04600v1`): two
linear codes of the same block length over a finite field are monomially equivalent if and only if
they are isometrically equivalent.

## Main declarations

* `Papers.arxiv_2403_04600.isMonomialEquivalent_iff_isIsometricEquivalent`: MacWilliams
  equivalence theorem for linear codes `C₁ : LinearCode F ι` and `C₂ : LinearCode F κ` over a
  finite field `F` with `Fintype.card ι = Fintype.card κ`.
* `Papers.arxiv_2403_04600.isMonomialEquivalent_iff_isIsometricEquivalent_fin`: specialization
  to linear codes of fixed block length `n : ℕ` (`Fin n → F`).

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Theorem 2.3 (Bogart–Goldberg–Gordon, Corollary 1; lines 258–262).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Matrix TauCeti

section MacWilliamsEquivalence

private lemma isMonomialEquivalent_reindex_left {F ι ι' κ : Type*} [Field F]
    (C : LinearCode F ι) (e : ι' ≃ ι) (D : LinearCode F κ) :
    IsMonomialEquivalent (TauCeti.reindex C e) D ↔ IsMonomialEquivalent C D := by
  constructor <;> intro h
  · exact (isPermutationEquivalent_reindex C e).isMonomialEquivalent.symm.trans h
  · exact (isPermutationEquivalent_reindex C e).isMonomialEquivalent.trans h

private lemma isMonomialEquivalent_reindex_right {F ι κ κ' : Type*} [Field F]
    (C : LinearCode F ι) (D : LinearCode F κ) (e : κ' ≃ κ) :
    IsMonomialEquivalent C (TauCeti.reindex D e) ↔ IsMonomialEquivalent C D := by
  constructor <;> intro h
  · exact h.trans (isPermutationEquivalent_reindex D e).isMonomialEquivalent
  · exact h.trans (isPermutationEquivalent_reindex D e).isMonomialEquivalent.symm

private lemma isIsometricEquivalent_reindex_left {F ι ι' κ : Type*} [Field F]
    [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq F]
    (C : LinearCode F ι) (e : ι' ≃ ι) (D : LinearCode F κ) :
    IsIsometricEquivalent (TauCeti.reindex C e) D ↔ IsIsometricEquivalent C D := by
  have hiso : IsIsometricEquivalent (TauCeti.reindex C e) C :=
    isIsometricEquivalent_of_isMonomialEquivalent
      (isPermutationEquivalent_reindex C e).isMonomialEquivalent
  exact ⟨fun h ↦ hiso.symm.trans h, fun h ↦ hiso.trans h⟩

private lemma isIsometricEquivalent_reindex_right {F ι κ κ' : Type*} [Field F]
    [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq F]
    (C : LinearCode F ι) (D : LinearCode F κ) (e : κ' ≃ κ) :
    IsIsometricEquivalent C (TauCeti.reindex D e) ↔ IsIsometricEquivalent C D := by
  have hiso : IsIsometricEquivalent (TauCeti.reindex D e) D :=
    isIsometricEquivalent_of_isMonomialEquivalent
      (isPermutationEquivalent_reindex D e).isMonomialEquivalent
  exact ⟨fun h ↦ h.trans hiso, fun h ↦ h.trans hiso.symm⟩

private lemma hammingNorm_eq_sub_card_zero {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (v : ι → F) :
    hammingNorm v = Fintype.card ι - #{j : ι | v j = 0} := by
  have hpart : #{j : ι | v j ≠ 0} + #{j : ι | v j = 0} = Fintype.card ι := by
    simpa [not_not] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun j : ι ↦ v j ≠ 0)
  rw [hammingNorm]
  omega

private def dotFunctional {F : Type*} [Field F] {k : ℕ} (c : Fin k → F) :
    (Fin k → F) →ₗ[F] F where
  toFun x := x ⬝ᵥ c
  map_add' x y := add_dotProduct x y c
  map_smul' r x := smul_dotProduct r x c

private lemma dotFunctional_ne_zero {F : Type*} [Field F] {k : ℕ} {c : Fin k → F} (hc : c ≠ 0) :
    dotFunctional c ≠ 0 := by
  intro h0
  apply hc
  ext i
  have h := LinearMap.congr_fun h0 (Pi.single i 1)
  have hdot : dotFunctional c (Pi.single i 1) = c i := by
    change Pi.single i (1 : F) ⬝ᵥ c = c i
    rw [single_dotProduct, one_mul]
  rw [LinearMap.zero_apply] at h
  exact hdot.symm.trans h

private lemma finrank_ker_dotFunctional_of_ne {F : Type*} [Field F] {k : ℕ} {c : Fin k → F}
    (hc : c ≠ 0) :
    Module.finrank F (LinearMap.ker (dotFunctional c)) = k - 1 := by
  have hne : dotFunctional c ≠ 0 := dotFunctional_ne_zero hc
  have hr_pos : 0 < Module.finrank F (LinearMap.range (dotFunctional c)) := by
    refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
    intro hbot
    apply hne
    refine LinearMap.ext fun x ↦ ?_
    have hx : dotFunctional c x ∈ (⊥ : Submodule F F) := hbot ▸ LinearMap.mem_range_self _ x
    exact (Submodule.mem_bot F).mp hx
  have hr_le : Module.finrank F (LinearMap.range (dotFunctional c)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (dotFunctional c))
  have hr_eq : Module.finrank F (LinearMap.range (dotFunctional c)) = 1 := by omega
  have hsum := (dotFunctional c).finrank_range_add_finrank_ker
  rw [hr_eq, Module.finrank_fin_fun] at hsum
  omega

private lemma card_filter_dotProduct_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (c : Fin k → F) :
    #{x : Fin k → F | x ⬝ᵥ c = 0} =
      if c = 0 then Fintype.card F ^ k else Fintype.card F ^ (k - 1) := by
  classical
  split_ifs with hc
  · subst hc
    simp [dotProduct_zero, Fintype.card_fin]
  · rw [← Fintype.card_subtype]
    have heq : Fintype.card {x : Fin k → F // x ⬝ᵥ c = 0} =
        Fintype.card (LinearMap.ker (dotFunctional c)) :=
      Fintype.card_congr (Equiv.refl _)
    rw [heq]
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (dotFunctional c)),
      finrank_ker_dotFunctional_of_ne hc]

private lemma domRestrict_dotFunctional_eq_zero_iff {F : Type*} [Field F] {k : ℕ}
    {v c : Fin k → F} (hv : v ≠ 0) :
    (dotFunctional c).domRestrict (LinearMap.ker (dotFunctional v)) = 0 ↔ c ∈ F ∙ v := by
  constructor
  · intro h0
    have hex_i : ∃ i : Fin k, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex_i
    let u : Fin k → F := Pi.single i (v i)⁻¹
    have huv : u ⬝ᵥ v = 1 := by
      simp [u, single_dotProduct, inv_mul_cancel₀ hi]
    refine Submodule.mem_span_singleton.mpr ⟨u ⬝ᵥ c, ?_⟩
    have hdiff : c - (u ⬝ᵥ c) • v = 0 := by
      refine dotProduct_eq_zero _ fun x ↦ ?_
      rw [dotProduct_comm]
      have hxH : x - (x ⬝ᵥ v) • u ∈ LinearMap.ker (dotFunctional v) := by
        change (x - (x ⬝ᵥ v) • u) ⬝ᵥ v = 0
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, huv, mul_one, sub_self]
      have hxc := LinearMap.congr_fun h0 ⟨x - (x ⬝ᵥ v) • u, hxH⟩
      change (x - (x ⬝ᵥ v) • u) ⬝ᵥ c = 0 at hxc
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hxc
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linear_combination hxc
    exact (sub_eq_zero.mp hdiff).symm
  · intro hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
    change x ⬝ᵥ (a • v) = 0
    have hxv : x ⬝ᵥ v = 0 := hx
    rw [dotProduct_smul, hxv, smul_zero]

private lemma card_filter_dotProduct_hyperplane_mem {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {v c : Fin k → F} (hv : v ≠ 0) (hc : c ∈ F ∙ v) :
    #{x : Fin k → F | x ⬝ᵥ v = 0 ∧ x ⬝ᵥ c = 0} = Fintype.card F ^ (k - 1) := by
  let H := LinearMap.ker (dotFunctional v)
  let ψ := (dotFunctional c).domRestrict H
  have hcard : #{x : Fin k → F | x ⬝ᵥ v = 0 ∧ x ⬝ᵥ c = 0} = Nat.card (LinearMap.ker ψ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  classical
  rw [hcard, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ψ)]
  have hψ : ψ = 0 := (domRestrict_dotFunctional_eq_zero_iff hv).mpr hc
  rw [hψ, LinearMap.ker_zero, finrank_top, finrank_ker_dotFunctional_of_ne hv]

private lemma card_filter_dotProduct_hyperplane_not_mem {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {v c : Fin k → F} (hv : v ≠ 0) (hc : c ∉ F ∙ v) :
    #{x : Fin k → F | x ⬝ᵥ v = 0 ∧ x ⬝ᵥ c = 0} = Fintype.card F ^ (k - 2) := by
  let H := LinearMap.ker (dotFunctional v)
  let ψ := (dotFunctional c).domRestrict H
  have hcard : #{x : Fin k → F | x ⬝ᵥ v = 0 ∧ x ⬝ᵥ c = 0} = Nat.card (LinearMap.ker ψ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  classical
  rw [hcard, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ψ)]
  have hψ : ψ ≠ 0 := fun h0 ↦ hc ((domRestrict_dotFunctional_eq_zero_iff hv).mp h0)
  have hr_pos : 0 < Module.finrank F (LinearMap.range ψ) := by
    refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
    intro hbot
    apply hψ
    refine LinearMap.ext fun x ↦ ?_
    have hx : ψ x ∈ (⊥ : Submodule F F) := hbot ▸ LinearMap.mem_range_self _ x
    exact (Submodule.mem_bot F).mp hx
  have hr_le : Module.finrank F (LinearMap.range ψ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ)
  have hr_eq : Module.finrank F (LinearMap.range ψ) = 1 := by omega
  have hsum := ψ.finrank_range_add_finrank_ker
  rw [hr_eq, finrank_ker_dotFunctional_of_ne hv] at hsum
  congr 1
  omega

private lemma ne_zero_implies_one_le {F : Type*} [Field F] {k : ℕ} {v : Fin k → F} (hv : v ≠ 0) :
    1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact hv (Subsingleton.elim v 0)

private lemma not_mem_span_implies_two_le {F : Type*} [Field F] {k : ℕ} {v c : Fin k → F}
    (hv : v ≠ 0) (hc : c ∉ F ∙ v) : 2 ≤ k := by
  have hk1 : 1 ≤ k := ne_zero_implies_one_le hv
  by_contra hk
  have hk_eq : k = 1 := by omega
  subst hk_eq
  have htop : F ∙ v = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero v hv).mp (Module.finrank_fin_fun F)
  exact hc (htop ▸ Submodule.mem_top)

private lemma sum_zeroCount_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}
    (hk : 1 ≤ k) (G : Matrix (Fin k) (Fin n) F) :
    (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G.col j = 0} : ℤ)) =
      (Fintype.card F : ℤ) ^ (k - 1) *
        (((Fintype.card F : ℤ) - 1) * #{j : Fin n | G.col j = 0} + n) := by
  have hswap :
      (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G.col j = 0} : ℤ)) =
        ∑ j : Fin n, (#{x : Fin k → F | x ⬝ᵥ G.col j = 0} : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ j : Fin n,
      (#{x : Fin k → F | x ⬝ᵥ G.col j = 0} : ℤ) =
        (Fintype.card F : ℤ) ^ (k - 1) *
          (((Fintype.card F : ℤ) - 1) * (if G.col j = 0 then 1 else 0) + 1) := by
    intro j
    rw [card_filter_dotProduct_eq_zero]
    split_ifs with hj
    · have hk' : k = (k - 1) + 1 := by omega
      push_cast
      conv_lhs => rw [hk', pow_succ]
      ring
    · push_cast
      ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

private lemma hyperplane_diff_zeroCount_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) {v : Fin k → F} (hv : v ≠ 0) :
    (Fintype.card F : ℤ) * (∑ x ∈ Finset.univ.filter (fun x : Fin k → F ↦ x ⬝ᵥ v = 0),
        (#{j : Fin n | x ⬝ᵥ G.col j = 0} : ℤ)) -
      (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G.col j = 0} : ℤ)) =
        ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (k - 1) *
          (Nat.card {j : Fin n // G.col j ≠ 0 ∧ G.col j ∈ F ∙ v} : ℤ) := by
  have hk1 : 1 ≤ k := ne_zero_implies_one_le hv
  have hswap1 :
      (∑ x ∈ Finset.univ.filter (fun x : Fin k → F ↦ x ⬝ᵥ v = 0),
          (#{j : Fin n | x ⬝ᵥ G.col j = 0} : ℤ)) =
        ∑ j : Fin n, (#{x : Fin k → F | x ⬝ᵥ v = 0 ∧ x ⬝ᵥ G.col j = 0} : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_filter]
    have hinner :
        (∑ x : Fin k → F,
            if x ⬝ᵥ v = 0 then ∑ j : Fin n, (if x ⬝ᵥ G.col j = 0 then (1 : ℤ) else 0) else 0) =
          ∑ x : Fin k → F, ∑ j : Fin n,
            (if x ⬝ᵥ v = 0 ∧ x ⬝ᵥ G.col j = 0 then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ⬝ᵥ v = 0 <;> simp [hx]
    rw [hinner, Finset.sum_comm]
  have hswap2 :
      (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G.col j = 0} : ℤ)) =
        ∑ j : Fin n, (#{x : Fin k → F | x ⬝ᵥ G.col j = 0} : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap1, hswap2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let f : Fin n → ℤ := fun j ↦
    (Fintype.card F : ℤ) * (#{x : Fin k → F | x ⬝ᵥ v = 0 ∧ x ⬝ᵥ G.col j = 0} : ℤ) -
      (#{x : Fin k → F | x ⬝ᵥ G.col j = 0} : ℤ)
  change ∑ j : Fin n, f j = _
  classical
  have hf : ∀ j : Fin n, f j =
      if G.col j ≠ 0 ∧ G.col j ∈ F ∙ v then
        ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (k - 1)
      else 0 := by
    intro j
    dsimp only [f]
    by_cases hj0 : G.col j = 0
    · have hjv : G.col j ∈ F ∙ v := hj0 ▸ Submodule.zero_mem _
      rw [card_filter_dotProduct_hyperplane_mem hv hjv, card_filter_dotProduct_eq_zero]
      simp only [hj0, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      have hk' : k = (k - 1) + 1 := by omega
      push_cast
      conv_lhs => rhs; rw [hk', pow_succ]
      ring
    · by_cases hjv : G.col j ∈ F ∙ v
      · rw [card_filter_dotProduct_hyperplane_mem hv hjv, card_filter_dotProduct_eq_zero]
        simp only [hj0, hjv, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        push_cast
        ring
      · have hk2 : 2 ≤ k := not_mem_span_implies_two_le hv hjv
        have hk' : k - 1 = (k - 2) + 1 := by omega
        rw [card_filter_dotProduct_hyperplane_not_mem hv hjv, card_filter_dotProduct_eq_zero]
        simp only [hj0, hjv, ↓reduceIte, ne_eq, not_false_eq_true, and_false]
        push_cast
        conv_lhs => rhs; rw [hk', pow_succ]
        ring
  rw [Finset.sum_congr rfl fun j _ ↦ hf j]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma span_col_eq_span_iff {F : Type*} [Field F] {k : ℕ} {v w : Fin k → F}
    (hv : v ≠ 0) :
    F ∙ w = F ∙ v ↔ w ≠ 0 ∧ w ∈ F ∙ v := by
  constructor
  · intro heq
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Submodule.span_zero_singleton] at heq
      have hv_mem : v ∈ (⊥ : Submodule F (Fin k → F)) := heq ▸ Submodule.mem_span_singleton_self v
      exact hv ((Submodule.mem_bot F).mp hv_mem)
    exact ⟨hw0, heq ▸ Submodule.mem_span_singleton_self w⟩
  · rintro ⟨hw0, hwv⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hwv
    have ha : a ≠ 0 := fun ha0 ↦ hw0 (by simp [ha0])
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) v

private lemma card_line_fibers_eq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (G₁ G₂ : Matrix (Fin k) (Fin n) F)
    (hzeros : ∀ x : Fin k → F,
      #{j : Fin n | x ⬝ᵥ G₁.col j = 0} = #{j : Fin n | x ⬝ᵥ G₂.col j = 0})
    (L : Submodule F (Fin k → F)) :
    Nat.card {j : Fin n // F ∙ G₁.col j = L} = Nat.card {j : Fin n // F ∙ G₂.col j = L} := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℤ) < Fintype.card F := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hq
  have hqm1_ne : (Fintype.card F : ℤ) - 1 ≠ 0 := by omega
  have hpow_ne : (Fintype.card F : ℤ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
  have hsum_eq :
      (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G₁.col j = 0} : ℤ)) =
        ∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G₂.col j = 0} : ℤ) :=
    Finset.sum_congr rfl fun x _ ↦ congrArg Nat.cast (hzeros x)
  by_cases hL : ∃ v : Fin k → F, F ∙ v = L
  · obtain ⟨v, rfl⟩ := hL
    by_cases hv : v = 0
    · subst hv
      rw [Submodule.span_zero_singleton]
      have hz₁ : Nat.card {j : Fin n // F ∙ G₁.col j = ⊥} = #{j : Fin n | G₁.col j = 0} := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp)
      have hz₂ : Nat.card {j : Fin n // F ∙ G₂.col j = ⊥} = #{j : Fin n | G₂.col j = 0} := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp)
      rw [hz₁, hz₂]
      have hs1 := sum_zeroCount_eq hk G₁
      have hs2 := sum_zeroCount_eq hk G₂
      rw [hsum_eq, hs2] at hs1
      have hmul :
          ((Fintype.card F : ℤ) - 1) * #{j : Fin n | G₁.col j = 0} + n =
            ((Fintype.card F : ℤ) - 1) * #{j : Fin n | G₂.col j = 0} + n :=
        mul_left_cancel₀ hpow_ne hs1.symm
      have hmul' :
          ((Fintype.card F : ℤ) - 1) * #{j : Fin n | G₁.col j = 0} =
            ((Fintype.card F : ℤ) - 1) * #{j : Fin n | G₂.col j = 0} :=
        add_right_cancel hmul
      exact_mod_cast mul_left_cancel₀ hqm1_ne hmul'
    · have h1 := hyperplane_diff_zeroCount_eq G₁ hv
      have h2 := hyperplane_diff_zeroCount_eq G₂ hv
      have hlhs :
          (Fintype.card F : ℤ) * (∑ x ∈ Finset.univ.filter (fun x : Fin k → F ↦ x ⬝ᵥ v = 0),
              (#{j : Fin n | x ⬝ᵥ G₁.col j = 0} : ℤ)) -
            (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G₁.col j = 0} : ℤ)) =
          (Fintype.card F : ℤ) * (∑ x ∈ Finset.univ.filter (fun x : Fin k → F ↦ x ⬝ᵥ v = 0),
              (#{j : Fin n | x ⬝ᵥ G₂.col j = 0} : ℤ)) -
            (∑ x : Fin k → F, (#{j : Fin n | x ⬝ᵥ G₂.col j = 0} : ℤ)) := by
        have hsub :
            (∑ x ∈ Finset.univ.filter (fun x : Fin k → F ↦ x ⬝ᵥ v = 0),
                (#{j : Fin n | x ⬝ᵥ G₁.col j = 0} : ℤ)) =
              ∑ x ∈ Finset.univ.filter (fun x : Fin k → F ↦ x ⬝ᵥ v = 0),
                (#{j : Fin n | x ⬝ᵥ G₂.col j = 0} : ℤ) :=
          Finset.sum_congr rfl fun x _ ↦ congrArg Nat.cast (hzeros x)
        rw [hsub, hsum_eq]
      rw [hlhs, h2] at h1
      have hcoeff : ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (k - 1) ≠ 0 :=
        mul_ne_zero hqm1_ne hpow_ne
      have hcount :
          (Nat.card {j : Fin n // G₁.col j ≠ 0 ∧ G₁.col j ∈ F ∙ v} : ℤ) =
            Nat.card {j : Fin n // G₂.col j ≠ 0 ∧ G₂.col j ∈ F ∙ v} :=
        mul_left_cancel₀ hcoeff h1.symm
      have hcount_nat :
          Nat.card {j : Fin n // G₁.col j ≠ 0 ∧ G₁.col j ∈ F ∙ v} =
            Nat.card {j : Fin n // G₂.col j ≠ 0 ∧ G₂.col j ∈ F ∙ v} := by
        exact_mod_cast hcount
      have hf₁ : Nat.card {j : Fin n // F ∙ G₁.col j = F ∙ v} =
          Nat.card {j : Fin n // G₁.col j ≠ 0 ∧ G₁.col j ∈ F ∙ v} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ span_col_eq_span_iff hv)
      have hf₂ : Nat.card {j : Fin n // F ∙ G₂.col j = F ∙ v} =
          Nat.card {j : Fin n // G₂.col j ≠ 0 ∧ G₂.col j ∈ F ∙ v} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ span_col_eq_span_iff hv)
      rw [hf₁, hf₂, hcount_nat]
  · exact Nat.card_congr
      ⟨fun j ↦ False.elim (hL ⟨G₁.col j.1, j.2⟩),
       fun j ↦ False.elim (hL ⟨G₂.col j.1, j.2⟩),
       fun j ↦ False.elim (hL ⟨G₁.col j.1, j.2⟩),
       fun j ↦ False.elim (hL ⟨G₂.col j.1, j.2⟩)⟩

private theorem isMonomialEquivalent_of_isIsometricEquivalent_fin {F : Type*} [Field F]
    [Finite F] [DecidableEq F] {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)}
    (h : IsIsometricEquivalent C₁ C₂) :
    IsMonomialEquivalent C₁ C₂ := by
  obtain ⟨φ, hφ⟩ := (isIsometricEquivalent_def C₁ C₂).mp h
  by_cases hk0 : Module.finrank F C₁ = 0
  · have hk0' : Module.finrank F C₂ = 0 := φ.finrank_eq.symm.trans hk0
    have hC₁ : C₁ = ⊥ := Submodule.finrank_eq_zero.mp hk0
    have hC₂ : C₂ = ⊥ := Submodule.finrank_eq_zero.mp hk0'
    rw [hC₁, hC₂]
  · set k := Module.finrank F C₁
    have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let b : Module.Basis (Fin k) F C₁ := Module.finBasis F C₁
    let G₁ : Matrix (Fin k) (Fin n) F := Matrix.of fun r ↦ (b r : Fin n → F)
    let G₂ : Matrix (Fin k) (Fin n) F := Matrix.of fun r ↦ (φ (b r) : Fin n → F)
    have hG₁ : G₁.generatedBy = C₁ :=
      (LinearCode.isGeneratorMatrix_def C₁ G₁).mp (LinearCode.isGeneratorMatrix_of_basis b)
    have hG₂ : G₂.generatedBy = C₂ :=
      (LinearCode.isGeneratorMatrix_def C₂ G₂).mp
        (LinearCode.isGeneratorMatrix_of_basis (b.map φ))
    have hzeros : ∀ x : Fin k → F,
        #{j : Fin n | x ⬝ᵥ G₁.col j = 0} = #{j : Fin n | x ⬝ᵥ G₂.col j = 0} := by
      intro x
      let c : C₁ := ∑ r : Fin k, x r • b r
      have hc₁ : x ᵥ* G₁ = (c : Fin n → F) := by
        rw [Matrix.vecMul_eq_sum]
        ext j
        simp [c, G₁]
      have hc₂ : x ᵥ* G₂ = (φ c : Fin n → F) := by
        rw [Matrix.vecMul_eq_sum]
        ext j
        simp [c, G₂, map_sum, map_smul]
      have hnorm : hammingNorm (x ᵥ* G₁) = hammingNorm (x ᵥ* G₂) := by
        rw [hc₁, hc₂, ← hammingDist_zero_right (c : Fin n → F),
          ← hammingDist_zero_right (φ c : Fin n → F)]
        have hzero : (φ 0 : Fin n → F) = (0 : Fin n → F) := by simp
        have hφ0 := hφ c 0
        rw [hzero] at hφ0
        exact hφ0.symm
      have hcard₁ : #{j : Fin n | x ⬝ᵥ G₁.col j = 0} = n - hammingNorm (x ᵥ* G₁) := by
        have h1 := hammingNorm_eq_sub_card_zero (x ᵥ* G₁)
        rw [Fintype.card_fin] at h1
        have hle : #{j : Fin n | (x ᵥ* G₁) j = 0} ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
            (fun j ↦ (x ᵥ* G₁) j = 0)
        have hflt : #{j : Fin n | (x ᵥ* G₁) j = 0} = #{j : Fin n | x ⬝ᵥ G₁.col j = 0} := by
          simp_rw [Matrix.vecMul_apply]
          exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
        rw [← hflt, h1, Nat.sub_sub_self hle]
      have hcard₂ : #{j : Fin n | x ⬝ᵥ G₂.col j = 0} = n - hammingNorm (x ᵥ* G₂) := by
        have h2 := hammingNorm_eq_sub_card_zero (x ᵥ* G₂)
        rw [Fintype.card_fin] at h2
        have hle : #{j : Fin n | (x ᵥ* G₂) j = 0} ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
            (fun j ↦ (x ᵥ* G₂) j = 0)
        have hflt : #{j : Fin n | (x ᵥ* G₂) j = 0} = #{j : Fin n | x ⬝ᵥ G₂.col j = 0} := by
          simp_rw [Matrix.vecMul_apply]
          exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
        rw [← hflt, h2, Nat.sub_sub_self hle]
      rw [hcard₁, hcard₂, hnorm]
    let line₁ : Fin n → Submodule F (Fin k → F) := fun j ↦ F ∙ G₁.col j
    let line₂ : Fin n → Submodule F (Fin k → F) := fun j ↦ F ∙ G₂.col j
    have hfib_nat : ∀ L : Submodule F (Fin k → F),
        Nat.card {j : Fin n // line₁ j = L} = Nat.card {j : Fin n // line₂ j = L} :=
      fun L ↦ card_line_fibers_eq hk G₁ G₂ hzeros L
    classical
    have hfib : ∀ L : Submodule F (Fin k → F),
        Fintype.card {j : Fin n // line₁ j = L} = Fintype.card {j : Fin n // line₂ j = L} := by
      intro L
      simpa [Nat.card_eq_fintype_card] using hfib_nat L
    let e : Fin n ≃ Fin n :=
      (Equiv.sigmaFiberEquiv line₁).symm.trans
        ((Equiv.sigmaCongrRight fun L ↦ Fintype.equivOfCardEq (hfib L)).trans
          (Equiv.sigmaFiberEquiv line₂))
    have he_line : ∀ j : Fin n, line₂ (e j) = line₁ j := by
      intro j
      exact ((Fintype.equivOfCardEq (hfib (line₁ j))) ⟨j, rfl⟩).2
    have hex_u : ∀ j : Fin n, ∃ u : Fˣ, (u : F) • G₁.col j = G₂.col (e j) := by
      intro j
      by_cases hj : G₁.col j = 0
      · have hline : line₂ (e j) = ⊥ := by
          rw [he_line j]
          simp [line₁, hj]
        have hj2 : G₂.col (e j) = 0 := by
          have hmem : G₂.col (e j) ∈ (⊥ : Submodule F (Fin k → F)) :=
            hline ▸ Submodule.mem_span_singleton_self _
          exact (Submodule.mem_bot F).mp hmem
        exact ⟨1, by simp [hj, hj2]⟩
      · have hmem : G₂.col (e j) ∈ line₁ j := by
          rw [← he_line j]
          exact Submodule.mem_span_singleton_self _
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
        have ha0 : a ≠ 0 := by
          intro h0
          have hj2 : G₂.col (e j) = 0 := by simpa [h0] using ha.symm
          have hbot : line₁ j = ⊥ := by
            rw [← he_line j]
            simp [line₂, hj2]
          exact hj ((Submodule.mem_bot F).mp (hbot ▸ Submodule.mem_span_singleton_self _))
        exact ⟨Units.mk0 a ha0, ha⟩
    let u : Fin n → Fˣ := fun j ↦ Classical.choose (hex_u j)
    have hu : ∀ j : Fin n, (u j : F) • G₁.col j = G₂.col (e j) :=
      fun j ↦ Classical.choose_spec (hex_u j)
    refine isMonomialEquivalent_iff.mpr ⟨u, e, ?_⟩
    have hrow : ∀ r : Fin k,
        monomialEquiv u e (G₁.row r) = G₂.row r := by
      intro r
      ext m
      obtain ⟨j, rfl⟩ := e.surjective m
      rw [monomialEquiv_apply, Equiv.symm_apply_apply]
      have hcol := congrFun (hu j) r
      simpa [Matrix.row_apply, Matrix.col_apply, smul_eq_mul] using hcol
    rw [← hG₁, ← hG₂, Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows,
      Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r, (hrow r).symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, hrow r⟩

/-- **MacWilliams equivalence theorem** (Bogart–Goldberg–Gordon, Corollary 1; Theorem 2.3): two
linear codes of the same length over a finite field are monomially equivalent if and only if they
are isometrically equivalent. -/
theorem isMonomialEquivalent_iff_isIsometricEquivalent {F ι κ : Type*} [Field F] [Finite F]
    [Fintype ι] [Fintype κ] [DecidableEq F] (hcard : Fintype.card ι = Fintype.card κ)
    (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    IsMonomialEquivalent C₁ C₂ ↔ IsIsometricEquivalent C₁ C₂ := by
  refine ⟨isIsometricEquivalent_of_isMonomialEquivalent, fun h ↦ ?_⟩
  let e₁ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e₂ : Fin (Fintype.card ι) ≃ κ := (Fintype.equivFinOfCardEq hcard.symm).symm
  have h' : IsIsometricEquivalent (TauCeti.reindex C₁ e₁) (TauCeti.reindex C₂ e₂) :=
    (isIsometricEquivalent_reindex_right _ _ _).mpr
      ((isIsometricEquivalent_reindex_left _ _ _).mpr h)
  have hm := isMonomialEquivalent_of_isIsometricEquivalent_fin h'
  exact (isMonomialEquivalent_reindex_left _ _ _).mp
    ((isMonomialEquivalent_reindex_right _ _ _).mp hm)

/-- MacWilliams equivalence theorem specialized to linear codes of block length `n : ℕ`
(`Fin n → F`). -/
theorem isMonomialEquivalent_iff_isIsometricEquivalent_fin {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {n : ℕ} (C₁ C₂ : LinearCode F (Fin n)) :
    IsMonomialEquivalent C₁ C₂ ↔ IsIsometricEquivalent C₁ C₂ :=
  isMonomialEquivalent_iff_isIsometricEquivalent rfl C₁ C₂

end MacWilliamsEquivalence

end Papers.arxiv_2403_04600
