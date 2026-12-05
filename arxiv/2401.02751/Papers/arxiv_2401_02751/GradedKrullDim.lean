module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs

import PaperLib.RingTheory.KrullDimension.DimensionDrop
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Papers.arxiv_2401_02751.ExtendedReesDim
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Krull Dimension of Noetherian Graded Algebras over a Local Base

This module proves that for a Noetherian `ℕ`-graded `A`-algebra `R` over a Noetherian local ring
`(A, 𝔪)` with `R_0 = A`, `ringKrullDim R` equals the height of the unique graded maximal ideal
`𝔪 + R_+`.

## Main declarations

* `Papers.«arxiv-2401.02751».gradeZeroRingHom`: canonical ring map `A →+* ℛ 0`.
* `Papers.«arxiv-2401.02751».gradedMaximalIdeal`: unique graded maximal ideal `𝔪 + R_+`.
* `Papers.«arxiv-2401.02751».gradedMaximalIdeal_isMaximal`: maximality of `gradedMaximalIdeal ℛ`.
* `Papers.«arxiv-2401.02751».ringKrullDim_eq_height_gradedMaximal`:
  Krull dimension of a graded algebra equals the height of its graded maximal ideal.

## Source correspondence

* `main.tex`:
  * Section 5 (`\label{amao}`, line 596), citing Bruns–Herzog Theorem 4.5.6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02751

section GradedKrullDim

/-- Canonical ring homomorphism `A →+* ℛ 0` sending `a : A` to `algebraMap A R a ∈ ℛ 0`. -/
def gradeZeroRingHom {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] : A →+* ℛ 0 where
  toFun a := ⟨algebraMap A R a,
    Algebra.algebraMap_eq_smul_one (A := R) a ▸ Submodule.smul_mem _ a SetLike.GradedOne.one_mem⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

@[simp]
theorem coe_gradeZeroRingHom_apply {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] (a : A) :
    (gradeZeroRingHom ℛ a : R) = algebraMap A R a := by rfl

/-- The unique graded maximal ideal `𝔪 + R_+` of an `ℕ`-graded `A`-algebra `(R, ℛ)` over a local
ring `(A, 𝔪)`. -/
def gradedMaximalIdeal {A R : Type*} [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] : Ideal R :=
  (HomogeneousIdeal.liftGradeZero ℛ
    ((IsLocalRing.maximalIdeal A).map (gradeZeroRingHom ℛ))).toIdeal

/-- Unfolding lemma for `gradedMaximalIdeal`. -/
theorem gradedMaximalIdeal_def {A R : Type*} [CommRing A] [IsLocalRing A] [CommRing R]
    [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    gradedMaximalIdeal ℛ =
      (HomogeneousIdeal.liftGradeZero ℛ
        ((IsLocalRing.maximalIdeal A).map (gradeZeroRingHom ℛ))).toIdeal := by rfl

/-- The irrelevant ideal `R_+` is contained in `gradedMaximalIdeal ℛ`. -/
theorem irrelevant_le_gradedMaximalIdeal {A R : Type*} [CommRing A] [IsLocalRing A] [CommRing R]
    [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] :
    (HomogeneousIdeal.irrelevant ℛ).toIdeal ≤ gradedMaximalIdeal ℛ :=
  HomogeneousIdeal.irrelevant_le_liftGradeZero _

private def homogeneousCore {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] (P : Ideal R) : Ideal R where
  carrier := { x : R | ∀ n : ℕ, (DirectSum.decompose ℛ x n : R) ∈ P }
  add_mem' {x y} hx hy n := by
    rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
    exact P.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' r {x} hx n := by
    classical
    rw [smul_eq_mul]
    have hrx : r * x =
        (∑ i ∈ (DirectSum.decompose ℛ r).support, (DirectSum.decompose ℛ r i : R)) *
          (∑ j ∈ (DirectSum.decompose ℛ x).support, (DirectSum.decompose ℛ x j : R)) := by
      rw [DirectSum.sum_support_decompose ℛ r, DirectSum.sum_support_decompose ℛ x]
    rw [hrx, Finset.sum_mul, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine P.sum_mem fun i _ ↦ ?_
    rw [Finset.mul_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine P.sum_mem fun j _ ↦ ?_
    have hmem : (DirectSum.decompose ℛ r i : R) * (DirectSum.decompose ℛ x j : R) ∈ ℛ (i + j) :=
      SetLike.mul_mem_graded (DirectSum.decompose ℛ r i).2 (DirectSum.decompose ℛ x j).2
    by_cases hij : i + j = n
    · subst hij
      rw [DirectSum.decompose_of_mem_same ℛ hmem]
      exact P.mul_mem_left _ (hx j)
    · rw [DirectSum.decompose_of_mem_ne ℛ hmem hij]
      exact P.zero_mem

private lemma homogeneousCore_le {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] (P : Ideal R) :
    homogeneousCore ℛ P ≤ P := by
  classical
  intro x hx
  rw [← DirectSum.sum_support_decompose ℛ x]
  exact P.sum_mem fun n _ ↦ hx n

private lemma homogeneousCore_isHomogeneous {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] (P : Ideal R) :
    (homogeneousCore ℛ P).IsHomogeneous ℛ := by
  intro n x hx m
  by_cases hmn : m = n
  · subst hmn
    rw [DirectSum.decompose_of_mem_same ℛ (DirectSum.decompose ℛ x m).2]
    exact hx m
  · rw [DirectSum.decompose_of_mem_ne ℛ (DirectSum.decompose ℛ x n).2 (Ne.symm hmn)]
    exact P.zero_mem

private lemma homogeneousCore_isPrime {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] {P : Ideal R} (hP : P.IsPrime) :
    (homogeneousCore ℛ P).IsPrime := by
  classical
  refine ⟨fun htop ↦ hP.ne_top ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : R) ∈ homogeneousCore ℛ P := htop ▸ Submodule.mem_top
    have h10 := h1 0
    rw [DirectSum.decompose_of_mem_same ℛ SetLike.GradedOne.one_mem] at h10
    exact Ideal.eq_top_of_isUnit_mem P h10 isUnit_one
  · by_contra! hnot
    obtain ⟨ha, hb⟩ := hnot
    have hex_a : ∃ i : ℕ, (DirectSum.decompose ℛ a i : R) ∉ P := not_forall.mp ha
    have hex_b : ∃ j : ℕ, (DirectSum.decompose ℛ b j : R) ∉ P := not_forall.mp hb
    let i₀ := Nat.find hex_a
    let j₀ := Nat.find hex_b
    have hi₀ : (DirectSum.decompose ℛ a i₀ : R) ∉ P := Nat.find_spec hex_a
    have hj₀ : (DirectSum.decompose ℛ b j₀ : R) ∉ P := Nat.find_spec hex_b
    have hab_eq : a * b =
        (∑ i ∈ (DirectSum.decompose ℛ a).support, (DirectSum.decompose ℛ a i : R)) *
          (∑ j ∈ (DirectSum.decompose ℛ b).support, (DirectSum.decompose ℛ b j : R)) := by
      rw [DirectSum.sum_support_decompose ℛ a, DirectSum.sum_support_decompose ℛ b]
    have hdeg : (DirectSum.decompose ℛ (a * b) (i₀ + j₀) : R) ∈ P := hab (i₀ + j₀)
    rw [hab_eq, Finset.sum_mul, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum] at hdeg
    have hinner : ∀ i ∈ (DirectSum.decompose ℛ a).support,
        (DirectSum.decompose ℛ ((DirectSum.decompose ℛ a i : R) *
          ∑ j ∈ (DirectSum.decompose ℛ b).support, (DirectSum.decompose ℛ b j : R)) (i₀ + j₀) : R) -
        (if i = i₀ then (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j₀ : R)
          else 0) ∈ P := by
      intro i _
      rw [Finset.mul_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
        AddSubmonoidClass.coe_finsetSum]
      rcases eq_or_ne i i₀ with rfl | hii₀
      · rw [ite_eq_left rfl]
        by_cases hj₀_supp : j₀ ∈ (DirectSum.decompose ℛ b).support
        · rw [← Finset.add_sum_erase _ _ hj₀_supp]
          have hmem₀ : (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j₀ : R) ∈
              ℛ (i₀ + j₀) :=
            SetLike.mul_mem_graded (DirectSum.decompose ℛ a i₀).2 (DirectSum.decompose ℛ b j₀).2
          rw [DirectSum.decompose_of_mem_same ℛ hmem₀, add_sub_cancel_left]
          refine P.sum_mem fun j hj ↦ ?_
          have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hmem : (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j : R) ∈
              ℛ (i₀ + j) :=
            SetLike.mul_mem_graded (DirectSum.decompose ℛ a i₀).2 (DirectSum.decompose ℛ b j).2
          rw [DirectSum.decompose_of_mem_ne ℛ hmem (by omega)]
          exact P.zero_mem
        · have hb0' : DirectSum.decompose ℛ b j₀ = 0 := DFinsupp.notMem_support_iff.mp hj₀_supp
          have hb0 : (DirectSum.decompose ℛ b j₀ : R) = 0 := by rw [hb0', ZeroMemClass.coe_zero]
          exact absurd (hb0 ▸ P.zero_mem) hj₀
      · rw [ite_eq_right hii₀, sub_zero]
        refine P.sum_mem fun j _ ↦ ?_
        have hmem : (DirectSum.decompose ℛ a i : R) * (DirectSum.decompose ℛ b j : R) ∈
            ℛ (i + j) :=
          SetLike.mul_mem_graded (DirectSum.decompose ℛ a i).2 (DirectSum.decompose ℛ b j).2
        by_cases hij : i + j = i₀ + j₀
        · rw [← hij, DirectSum.decompose_of_mem_same ℛ hmem]
          rcases Nat.lt_or_gt_of_ne hii₀ with hlt_i | hgt_i
          · exact P.mul_mem_right _ (not_not.mp (Nat.find_min hex_a hlt_i))
          · exact P.mul_mem_left _ (not_not.mp (Nat.find_min hex_b (by omega : j < j₀)))
        · rw [DirectSum.decompose_of_mem_ne ℛ hmem hij]
          exact P.zero_mem
    have hdiff_mem : (∑ i ∈ (DirectSum.decompose ℛ a).support,
        (DirectSum.decompose ℛ ((DirectSum.decompose ℛ a i : R) *
          ∑ j ∈ (DirectSum.decompose ℛ b).support,
            (DirectSum.decompose ℛ b j : R)) (i₀ + j₀) : R)) -
        (∑ i ∈ (DirectSum.decompose ℛ a).support,
          if i = i₀ then (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j₀ : R)
          else 0) ∈ P := by
      rw [← Finset.sum_sub_distrib]
      exact P.sum_mem hinner
    have hsum_single : (∑ i ∈ (DirectSum.decompose ℛ a).support,
        if i = i₀ then (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j₀ : R)
        else 0) = (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j₀ : R) := by
      by_cases hi₀_supp : i₀ ∈ (DirectSum.decompose ℛ a).support
      · rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left rfl]
        · intro i _ hii₀; rw [ite_eq_right hii₀]
        · intro hnot_supp; exact absurd hi₀_supp hnot_supp
      · have ha0' : DirectSum.decompose ℛ a i₀ = 0 := DFinsupp.notMem_support_iff.mp hi₀_supp
        have ha0 : (DirectSum.decompose ℛ a i₀ : R) = 0 := by rw [ha0', ZeroMemClass.coe_zero]
        exact absurd (ha0 ▸ P.zero_mem) hi₀
    rw [hsum_single] at hdiff_mem
    have hprod_mem : (DirectSum.decompose ℛ a i₀ : R) * (DirectSum.decompose ℛ b j₀ : R) ∈ P := by
      simpa using P.sub_mem hdeg hdiff_mem
    rcases hP.mem_or_mem hprod_mem with ha_mem | hb_mem
    · exact hi₀ ha_mem
    · exact hj₀ hb_mem

private lemma not_exists_lt_lt_of_homogeneousCore_eq {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    {P₀ P₁ P₂ : Ideal R} (hP₀ : P₀.IsPrime) (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime)
    (h01 : P₀ < P₁) (h12 : P₁ < P₂)
    (hcore : homogeneousCore ℛ P₀ = homogeneousCore ℛ P₂) : False := by
  classical
  let H := homogeneousCore ℛ P₀
  have hH_prime : H.IsPrime := homogeneousCore_isPrime ℛ hP₀
  have hH_hom : H.IsHomogeneous ℛ := homogeneousCore_isHomogeneous ℛ P₀
  let D := R ⧸ H
  let 𝒟 := TauCeti.GradedAlgebra.quotientPiece ℛ H
  let _ : GradedAlgebra 𝒟 := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece ℛ H hH_hom
  let _ : IsDomain D := Ideal.Quotient.isDomain H
  let S : Submonoid D :=
    { carrier := { y : D | y ≠ 0 ∧ ∃ d : ℕ, y ∈ 𝒟 d }
      mul_mem' := fun {y₁ y₂} ⟨hy₁, d₁, hd₁⟩ ⟨hy₂, d₂, hd₂⟩ ↦
        ⟨mul_ne_zero hy₁ hy₂, d₁ + d₂, SetLike.mul_mem_graded hd₁ hd₂⟩
      one_mem' := ⟨one_ne_zero, 0, SetLike.GradedOne.one_mem⟩ }
  let L := Localization S
  let q₁ : Ideal D := P₁.map (Ideal.Quotient.mk H)
  let q₂ : Ideal D := P₂.map (Ideal.Quotient.mk H)
  have hHP₁ : H ≤ P₁ := (homogeneousCore_le ℛ P₀).trans h01.le
  have hHP₂ : H ≤ P₂ := hHP₁.trans h12.le
  have hcomap_mk : ∀ (I : Ideal R), H ≤ I →
      (I.map (Ideal.Quotient.mk H)).comap (Ideal.Quotient.mk H) = I := fun I hHI ↦ by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hsub : x - z ∈ H := Ideal.Quotient.eq.mp hzx.symm
    simpa using I.add_mem hz (hHI hsub)
  have hq₁_prime : q₁.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hHP₁
  have hq₂_prime : q₂.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hHP₂
  have hq₁_ne_bot : (⊥ : Ideal D) < q₁ := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    apply h01.not_ge
    have hP₁H : P₁ = H := by
      rw [← hcomap_mk P₁ hHP₁]
      change q₁.comap (Ideal.Quotient.mk H) = H
      rw [hbot]
      exact Ideal.mk_ker
    exact hP₁H.le.trans (homogeneousCore_le ℛ P₀)
  have hq₁_lt_q₂ : q₁ < q₂ := by
    refine lt_of_le_of_ne (Ideal.map_mono h12.le) fun heq ↦ h12.not_ge ?_
    rw [← hcomap_mk P₂ hHP₂, ← hcomap_mk P₁ hHP₁]
    exact (congrArg (Ideal.comap (Ideal.Quotient.mk H)) heq.symm).le
  have hq₂_disj : Disjoint (S : Set D) (q₂ : Set D) := by
    rw [Set.disjoint_left]
    rintro y ⟨hy_ne, d, hyd⟩ hyq₂
    obtain ⟨x, hxd, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff ℛ H).mp hyd
    have hxP₂ : x ∈ P₂ := by
      rw [← hcomap_mk P₂ hHP₂]
      exact hyq₂
    have hxH : x ∈ H := by
      change x ∈ homogeneousCore ℛ P₀
      rw [hcore]
      intro m
      by_cases hmd : m = d
      · subst hmd
        rw [DirectSum.decompose_of_mem_same ℛ hxd]
        exact hxP₂
      · rw [DirectSum.decompose_of_mem_ne ℛ hxd (Ne.symm hmd)]
        exact P₂.zero_mem
    exact hy_ne ((Ideal.Quotient.eq_zero_iff_mem).mpr hxH)
  have hq₁_disj : Disjoint (S : Set D) (q₁ : Set D) :=
    hq₂_disj.mono_right (Ideal.map_mono h12.le)
  have hq₁L_prime : (q₁.map (algebraMap D L)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L q₁ hq₁_prime hq₁_disj
  have hq₂L_prime : (q₂.map (algebraMap D L)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L q₂ hq₂_prime hq₂_disj
  have hbotL_prime : (⊥ : Ideal L).IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {z₁ z₂} hz ↦ ?_⟩
    · have h10 : (1 : L) = 0 := Ideal.mem_bot.mp (htop ▸ Submodule.mem_top)
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff S L (1 : D)).mp (by simpa using h10)
      exact s.2.1 (by simpa using hs)
    · obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S z₁
      obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective S z₂
      dsimp only at hz ⊢
      rw [← IsLocalization.mk'_mul, Ideal.mem_bot, IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨s₃, hs₃⟩ := hz
      have ha12 : a₁ * a₂ = 0 := (mul_eq_zero.mp hs₃).resolve_left s₃.2.1
      rcases mul_eq_zero.mp ha12 with rfl | rfl
      · left; simp
      · right; simp
  have hbotL_lt : (⊥ : Ideal L) < q₁.map (algebraMap D L) := by
    refine lt_of_le_of_ne bot_le fun heq ↦ hq₁_ne_bot.ne' ?_
    rw [eq_bot_iff]
    intro x hx
    have hx0 : algebraMap D L x = 0 :=
      Ideal.mem_bot.mp (heq.symm ▸ Ideal.mem_map_of_mem _ hx)
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff S L x).mp hx0
    exact Ideal.mem_bot.mpr ((mul_eq_zero.mp hs).resolve_left s.2.1)
  have hq₁L_lt : q₁.map (algebraMap D L) < q₂.map (algebraMap D L) := by
    refine lt_of_le_of_ne (Ideal.map_mono hq₁_lt_q₂.le) fun heq ↦ hq₁_lt_q₂.not_ge ?_
    have h1 := IsLocalization.under_map_of_isPrime_disjoint S L hq₁_prime hq₁_disj
    have h2 := IsLocalization.under_map_of_isPrime_disjoint S L hq₂_prime hq₂_disj
    rw [← h1, ← h2]
    exact (congrArg (fun I : Ideal L ↦ I.under D) heq.symm).le
  have hdim_ge_two : (2 : WithBot ℕ∞) ≤ ringKrullDim L := by
    have hht1 : (1 : ℕ∞) ≤ (q₁.map (algebraMap D L)).height := by
      have h0 := Ideal.height_add_one_le_of_lt_of_isPrime hbotL_lt
      exact (zero_add (1 : ℕ∞)) ▸ le_trans (add_le_add_left bot_le 1) h0
    have hht2 : (2 : ℕ∞) ≤ (q₂.map (algebraMap D L)).height := by
      have h1 : (1 : ℕ∞) + 1 ≤ (q₁.map (algebraMap D L)).height + 1 := add_le_add_left hht1 1
      exact h1.trans (Ideal.height_add_one_le_of_lt_of_isPrime hq₁L_lt)
    exact (WithBot.coe_le_coe.mpr hht2).trans Ideal.height_le_ringKrullDim_of_isPrime
  suffices hdim_le_one : ringKrullDim L ≤ 1 by
    have h21 : (2 : WithBot ℕ∞) ≤ 1 := hdim_ge_two.trans hdim_le_one
    norm_cast at h21
  let F : Subring L :=
    { carrier := { z : L | ∃ (d : ℕ) (a b : D) (ha : a ∈ 𝒟 d) (hb : b ∈ 𝒟 d) (hb_ne : b ≠ 0),
        z = IsLocalization.mk' L a (⟨b, hb_ne, d, hb⟩ : S) }
      mul_mem' := by
        rintro _ _ ⟨d₁, a₁, b₁, ha₁, hb₁, hb₁_ne, rfl⟩ ⟨d₂, a₂, b₂, ha₂, hb₂, hb₂_ne, rfl⟩
        refine ⟨d₁ + d₂, a₁ * a₂, b₁ * b₂, SetLike.mul_mem_graded ha₁ ha₂,
          SetLike.mul_mem_graded hb₁ hb₂, mul_ne_zero hb₁_ne hb₂_ne, ?_⟩
        rw [← IsLocalization.mk'_mul]; rfl
      one_mem' := by
        refine ⟨0, 1, 1, SetLike.GradedOne.one_mem, SetLike.GradedOne.one_mem,
          one_ne_zero, ?_⟩
        rw [IsLocalization.eq_mk'_iff_mul_eq, one_mul]
      add_mem' := by
        rintro _ _ ⟨d₁, a₁, b₁, ha₁, hb₁, hb₁_ne, rfl⟩ ⟨d₂, a₂, b₂, ha₂, hb₂, hb₂_ne, rfl⟩
        let sb₁ : S := ⟨b₁, hb₁_ne, d₁, hb₁⟩
        let sb₂ : S := ⟨b₂, hb₂_ne, d₂, hb₂⟩
        refine ⟨d₁ + d₂, a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          add_mem (SetLike.mul_mem_graded ha₁ hb₂)
            (by simpa [add_comm] using SetLike.mul_mem_graded ha₂ hb₁),
          SetLike.mul_mem_graded hb₁ hb₂, mul_ne_zero hb₁_ne hb₂_ne, ?_⟩
        exact (IsLocalization.mk'_add (M := S) (S := L) a₁ a₂ sb₁ sb₂).symm
      zero_mem' := by
        refine ⟨0, 0, 1, (𝒟 0).zero_mem, SetLike.GradedOne.one_mem, one_ne_zero, ?_⟩
        exact (IsLocalization.mk'_zero (⟨1, one_ne_zero, 0, SetLike.GradedOne.one_mem⟩ : S)).symm
      neg_mem' := by
        rintro _ ⟨d, a, b, ha, hb, hb_ne, rfl⟩
        refine ⟨d, -a, b, (𝒟 d).neg_mem ha, hb, hb_ne, ?_⟩
        rw [← IsLocalization.mk'_neg] }
  have : IsDomain L :=
    IsLocalization.isDomain_localization fun _ hy ↦ mem_nonZeroDivisors_of_ne_zero hy.1
  have hF_unit : ∀ s : nonZeroDivisors F, IsUnit (F.subtype s) := by
    intro s
    have hs_ne : (s : F) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    obtain ⟨d, a, b, ha, hb, hb_ne, hz_eq⟩ := (s : F).2
    have ha_ne : a ≠ 0 := by
      rintro rfl
      apply hs_ne
      apply Subtype.ext
      simp at hz_eq
    let sa : S := ⟨a, ha_ne, d, ha⟩
    let sb : S := ⟨b, hb_ne, d, hb⟩
    refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' L b sa, ?_⟩
    change ((s : F) : L) * IsLocalization.mk' L b sa = 1
    rw [hz_eq, ← IsLocalization.mk'_mul, mul_comm a b]
    exact IsLocalization.mk'_self' L (x := sb * sa)
  let K := FractionRing F
  let ιK : K →+* L := IsLocalization.lift (M := nonZeroDivisors F) (g := F.subtype) hF_unit
  have hιK_eq : ∀ w : F, ιK (algebraMap F K w) = w.1 := fun w ↦ IsLocalization.lift_eq hF_unit w
  let PosDeg : Set ℕ :=
    { k : ℕ | 0 < k ∧ ∃ (da db : ℕ) (a b : D), a ∈ 𝒟 da ∧ b ∈ 𝒟 db ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (da : ℤ) - (db : ℤ) = (k : ℤ) }
  by_cases hPos : PosDeg.Nonempty
  · let k₀ := Nat.find hPos
    obtain ⟨hk₀_pos, da₀, db₀, a₀, b₀, ha₀, hb₀, ha₀_ne, hb₀_ne, hdeg₀⟩ := Nat.find_spec hPos
    let sa₀ : S := ⟨a₀, ha₀_ne, da₀, ha₀⟩
    let sb₀ : S := ⟨b₀, hb₀_ne, db₀, hb₀⟩
    let u₀ : Lˣ :=
      { val := IsLocalization.mk' L a₀ sb₀
        inv := IsLocalization.mk' L b₀ sa₀
        val_inv := by
          rw [← IsLocalization.mk'_mul, mul_comm a₀ b₀]
          exact IsLocalization.mk'_self' L (x := sb₀ * sa₀)
        inv_val := by
          rw [← IsLocalization.mk'_mul, mul_comm b₀ a₀]
          exact IsLocalization.mk'_self' L (x := sa₀ * sb₀) }
    let ψ : LaurentPolynomial K →+* L := LaurentPolynomial.eval₂ ιK u₀
    have hψ_surj : Function.Surjective ψ := by
      intro z
      obtain ⟨⟨x, ⟨b, hb_ne, db, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S z
      dsimp only
      let sb : S := ⟨b, hb_ne, db, hb⟩
      have hmk_add : ∀ x₁ x₂ : D,
          IsLocalization.mk' L (x₁ + x₂) sb =
            IsLocalization.mk' L x₁ sb + IsLocalization.mk' L x₂ sb := fun x₁ x₂ ↦ by
        rw [← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
        congr 1
        change (b * b) * (x₁ + x₂) = b * (x₁ * b + x₂ * b)
        ring
      have hx_sum : IsLocalization.mk' L x sb =
          ∑ da ∈ (DirectSum.decompose 𝒟 x).support,
            IsLocalization.mk' L (DirectSum.decompose 𝒟 x da : D) sb := by
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒟 x]
        induction (DirectSum.decompose 𝒟 x).support using Finset.induction_on with
        | empty => simp
        | @insert da T hda_not ih =>
          rw [Finset.sum_insert hda_not, Finset.sum_insert hda_not, hmk_add, ih]
      rw [hx_sum]
      suffices hmon : ∀ (da : ℕ) (a : D) (ha : a ∈ 𝒟 da),
          ∃ q : LaurentPolynomial K, ψ q = IsLocalization.mk' L a sb by
        induction (DirectSum.decompose 𝒟 x).support using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert da T hda_not ih =>
          rw [Finset.sum_insert hda_not]
          obtain ⟨q₁, hq₁⟩ := hmon da _ (DirectSum.decompose 𝒟 x da).2
          obtain ⟨q₂, hq₂⟩ := ih
          exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂]⟩
      intro da a ha
      by_cases ha_ne : a = 0
      · subst ha_ne; exact ⟨0, by simp⟩
      · let δ : ℤ := (da : ℤ) - (db : ℤ)
        let q : ℤ := δ / (k₀ : ℤ)
        let r : ℤ := δ % (k₀ : ℤ)
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg δ (by omega)
        have hr_lt : r < (k₀ : ℤ) := Int.emod_lt_of_pos δ (by omega)
        have hdiv : (k₀ : ℤ) * q + r = δ := Int.mul_ediv_add_emod δ (k₀ : ℤ)
        have hw_mem : IsLocalization.mk' L a sb * ((u₀ ^ (-q) : Lˣ) : L) ∈ F := by
          rcases le_or_gt 0 q with hq_nonneg | hq_neg
          · let qn : ℕ := q.toNat
            have hqn : q = (qn : ℤ) := (Int.toNat_of_nonneg hq_nonneg).symm
            have hu_pow : ((u₀ ^ (-q) : Lˣ) : L) =
                IsLocalization.mk' L (b₀ ^ qn) (⟨a₀ ^ qn, pow_ne_zero qn ha₀_ne, qn * da₀, by
                  simpa [smul_eq_mul] using SetLike.pow_mem_graded qn ha₀⟩ : S) := by
              rw [hqn, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
              have hinv : ((u₀⁻¹ : Lˣ) : L) = IsLocalization.mk' L b₀ sa₀ := rfl
              rw [hinv]
              induction qn with
              | zero => simp
              | succ m ih =>
                rw [pow_succ, pow_succ, ih, ← IsLocalization.mk'_mul]
                congr 1; apply Subtype.ext
                change a₀ ^ m * a₀ = a₀ ^ (m + 1); rw [pow_succ]
            rw [hu_pow, ← IsLocalization.mk'_mul]
            have hlin : ((da + qn * db₀ : ℕ) : ℤ) - ((db + qn * da₀ : ℕ) : ℤ) = r := by
              have h1 : ((da + qn * db₀ : ℕ) : ℤ) - ((db + qn * da₀ : ℕ) : ℤ) =
                  δ - (qn : ℤ) * ((da₀ : ℤ) - (db₀ : ℤ)) := by
                simp only [δ]; push_cast; ring
              rw [h1, hdeg₀, ← hqn]
              change δ - q * (k₀ : ℤ) = r
              linarith
            have hr0 : r = 0 := by
              by_contra hr_ne
              have hr_pos : 0 < r.toNat := by omega
              have hr_in : r.toNat ∈ PosDeg := by
                refine ⟨hr_pos, da + qn * db₀, db + qn * da₀, a * b₀ ^ qn, b * a₀ ^ qn,
                  SetLike.mul_mem_graded ha
                    (by simpa [smul_eq_mul] using SetLike.pow_mem_graded qn hb₀),
                  SetLike.mul_mem_graded hb
                    (by simpa [smul_eq_mul] using SetLike.pow_mem_graded qn ha₀),
                  mul_ne_zero ha_ne (pow_ne_zero qn hb₀_ne),
                  mul_ne_zero hb_ne (pow_ne_zero qn ha₀_ne), ?_⟩
                rw [hlin, Int.toNat_of_nonneg hr_nonneg]
              exact (Nat.find_min hPos (by omega : r.toNat < k₀)) hr_in
            have hdeg_eq : da + qn * db₀ = db + qn * da₀ := by omega
            refine ⟨db + qn * da₀, a * b₀ ^ qn, b * a₀ ^ qn,
              hdeg_eq ▸ SetLike.mul_mem_graded ha
                (by simpa [smul_eq_mul] using SetLike.pow_mem_graded qn hb₀),
              SetLike.mul_mem_graded hb
                (by simpa [smul_eq_mul] using SetLike.pow_mem_graded qn ha₀),
              mul_ne_zero hb_ne (pow_ne_zero qn ha₀_ne), rfl⟩
          · let q' : ℕ := (-q).toNat
            have hqq' : -q = (q' : ℤ) := by omega
            have hu_pow : ((u₀ ^ (-q) : Lˣ) : L) =
                IsLocalization.mk' L (a₀ ^ q') (⟨b₀ ^ q', pow_ne_zero q' hb₀_ne, q' * db₀, by
                  simpa [smul_eq_mul] using SetLike.pow_mem_graded q' hb₀⟩ : S) := by
              rw [hqq', zpow_natCast, Units.val_pow_eq_pow_val]
              induction q' with
              | zero => simp
              | succ m ih =>
                rw [pow_succ, pow_succ, ih, ← IsLocalization.mk'_mul]
                congr 1; apply Subtype.ext
                change b₀ ^ m * b₀ = b₀ ^ (m + 1); rw [pow_succ]
            rw [hu_pow, ← IsLocalization.mk'_mul]
            have hlin : ((da + q' * da₀ : ℕ) : ℤ) - ((db + q' * db₀ : ℕ) : ℤ) = r := by
              have h1 : ((da + q' * da₀ : ℕ) : ℤ) - ((db + q' * db₀ : ℕ) : ℤ) =
                  δ + (q' : ℤ) * ((da₀ : ℤ) - (db₀ : ℤ)) := by
                simp only [δ]; push_cast; ring
              rw [h1, hdeg₀, ← hqq']
              change δ + (-q) * (k₀ : ℤ) = r
              linarith
            have hr0 : r = 0 := by
              by_contra hr_ne
              have hr_pos : 0 < r.toNat := by omega
              have hr_in : r.toNat ∈ PosDeg := by
                refine ⟨hr_pos, da + q' * da₀, db + q' * db₀, a * a₀ ^ q', b * b₀ ^ q',
                  SetLike.mul_mem_graded ha
                    (by simpa [smul_eq_mul] using SetLike.pow_mem_graded q' ha₀),
                  SetLike.mul_mem_graded hb
                    (by simpa [smul_eq_mul] using SetLike.pow_mem_graded q' hb₀),
                  mul_ne_zero ha_ne (pow_ne_zero q' ha₀_ne),
                  mul_ne_zero hb_ne (pow_ne_zero q' hb₀_ne), ?_⟩
                rw [hlin, Int.toNat_of_nonneg hr_nonneg]
              exact (Nat.find_min hPos (by omega : r.toNat < k₀)) hr_in
            have hdeg_eq : da + q' * da₀ = db + q' * db₀ := by omega
            refine ⟨db + q' * db₀, a * a₀ ^ q', b * b₀ ^ q',
              hdeg_eq ▸ SetLike.mul_mem_graded ha
                (by simpa [smul_eq_mul] using SetLike.pow_mem_graded q' ha₀),
              SetLike.mul_mem_graded hb
                (by simpa [smul_eq_mul] using SetLike.pow_mem_graded q' hb₀),
              mul_ne_zero hb_ne (pow_ne_zero q' hb₀_ne), rfl⟩
        let w : F := ⟨_, hw_mem⟩
        refine ⟨LaurentPolynomial.C (algebraMap F K w) * LaurentPolynomial.T q, ?_⟩
        rw [LaurentPolynomial.eval₂_C_mul_T, hιK_eq w]
        change (w : L) * ((u₀ ^ q : Lˣ) : L) = IsLocalization.mk' L a sb
        simp only [w, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, mul_one]
    exact (ringKrullDim_le_of_surjective ψ hψ_surj).trans
      (ringKrullDim_laurentPolynomial_field_le_one K)
  · have hdeg0 : ∀ (d : ℕ) (y : D), y ∈ 𝒟 d → y ≠ 0 → d = 0 := by
      intro d y hyd hy_ne
      by_contra hd0
      exact hPos ⟨d, Nat.pos_of_ne_zero hd0, d, 0, y, 1, hyd, SetLike.GradedOne.one_mem,
        hy_ne, one_ne_zero, by simp⟩
    have hιK_surj : Function.Surjective ιK := by
      intro z
      obtain ⟨⟨x, ⟨b, hb_ne, db, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S z
      dsimp only
      let sb : S := ⟨b, hb_ne, db, hb⟩
      have hdb0 : db = 0 := hdeg0 db b hb hb_ne
      have hx0 : x ∈ 𝒟 0 := by
        rw [← DirectSum.sum_support_decompose 𝒟 x]
        refine (𝒟 0).sum_mem fun d _ ↦ ?_
        by_cases hxd0 : (DirectSum.decompose 𝒟 x d : D) = 0
        · rw [hxd0]; exact (𝒟 0).zero_mem
        · have hd0 : d = 0 := hdeg0 d _ (DirectSum.decompose 𝒟 x d).2 hxd0
          exact hd0 ▸ (DirectSum.decompose 𝒟 x d).2
      let w : F := ⟨IsLocalization.mk' L x sb, ⟨0, x, b, hx0, hdb0 ▸ hb, hb_ne, rfl⟩⟩
      exact ⟨algebraMap F K w, hιK_eq w⟩
    exact (ringKrullDim_le_of_surjective ιK hιK_surj).trans
      (by rw [ringKrullDim_eq_zero_of_field]; exact zero_le_one)

/-- Over a local ring `(A, 𝔪)`, if `R` is a nontrivial `ℕ`-graded `A`-algebra with `R_0 = A`, then
`gradedMaximalIdeal ℛ` is a maximal ideal of `R`. -/
theorem gradedMaximalIdeal_isMaximal {A R : Type*} [CommRing A] [IsLocalRing A]
    [CommRing R] [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    (hR₀ : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra A R)) [Nontrivial R] :
    (gradedMaximalIdeal ℛ).IsMaximal := by
  let ι₀ := gradeZeroRingHom ℛ
  let 𝔪₀ : Ideal (ℛ 0) := (IsLocalRing.maximalIdeal A).map ι₀
  let 𝔐 : Ideal R := gradedMaximalIdeal ℛ
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x h𝔐J hx𝔐 hxJ ↦ ?_⟩
  · have h1' : (1 : ℛ 0) ∈ 𝔪₀ := by
      rw [← map_one (GradedRing.projZeroRingHom' ℛ)]
      exact h1
    obtain ⟨a, ha, ha_eq⟩ := (Ideal.mem_map_iff_of_surjective ι₀ (by
      rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp (hR₀ y hy)
      exact ⟨a, rfl⟩)).mp h1'
    have ha1 : algebraMap A R a = 1 := congr_arg Subtype.val ha_eq
    have hunit : IsUnit (algebraMap A R (1 - a)) := by
      have h1a : IsUnit (1 - a) := IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
        (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (by simpa using add_mem hmem ha) isUnit_one)
      exact h1a.map (algebraMap A R)
    rw [map_sub, map_one, ha1, sub_self] at hunit
    exact not_isUnit_zero hunit
  · have hsub : x - GradedRing.projZeroRingHom ℛ x ∈ 𝔐 :=
      HomogeneousIdeal.irrelevant_le_liftGradeZero 𝔪₀
        (HomogeneousIdeal.sub_projZeroRingHom_mem_irrelevant ℛ x)
    have hx₀J : GradedRing.projZeroRingHom ℛ x ∈ J := by
      simpa using J.sub_mem hxJ (h𝔐J hsub)
    have hx₀𝔐 : GradedRing.projZeroRingHom ℛ x ∉ 𝔐 := fun hmem ↦
      hx𝔐 (by simpa using 𝔐.add_mem hsub hmem)
    obtain ⟨a, ha_eq⟩ := Algebra.mem_bot.mp (hR₀ _ (DirectSum.decompose ℛ x 0).2)
    have ha_not : a ∉ IsLocalRing.maximalIdeal A := by
      intro ha_mem
      apply hx₀𝔐
      change GradedRing.projZeroRingHom' ℛ (GradedRing.projZeroRingHom ℛ x) ∈ 𝔪₀
      have hidem : GradedRing.projZeroRingHom' ℛ (GradedRing.projZeroRingHom ℛ x) = ι₀ a := by
        apply Subtype.ext
        change GradedRing.projZeroRingHom ℛ (GradedRing.projZeroRingHom ℛ x) = algebraMap A R a
        rw [ha_eq]
        exact DirectSum.decompose_of_mem_same ℛ (DirectSum.decompose ℛ x 0).2
      rw [hidem]
      exact Ideal.mem_map_of_mem _ ha_mem
    have hunit : IsUnit (GradedRing.projZeroRingHom ℛ x) := by
      change IsUnit (DirectSum.decompose ℛ x 0 : R)
      rw [← ha_eq]
      exact (IsLocalRing.notMem_maximalIdeal.mp ha_not).map (algebraMap A R)
    exact J.eq_top_of_isUnit_mem hx₀J hunit ▸ Submodule.mem_top

/-- Over a Noetherian local ring `(A, 𝔪)`, the Krull dimension of a Noetherian `ℕ`-graded
`A`-algebra `R` with `R_0 = A` equals the height of the unique graded maximal ideal `𝔪 + R_+`. -/
theorem ringKrullDim_eq_height_gradedMaximal {A R : Type*} [CommRing A] [IsLocalRing A]
    [CommRing R] [IsNoetherianRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    (hR₀ : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra A R)) [Nontrivial R] :
    ringKrullDim R = (gradedMaximalIdeal ℛ).height := by
  classical
  let ι₀ := gradeZeroRingHom ℛ
  let 𝔪₀ : Ideal (ℛ 0) := (IsLocalRing.maximalIdeal A).map ι₀
  let 𝔐 : Ideal R := gradedMaximalIdeal ℛ
  have h𝔐_max : 𝔐.IsMaximal := gradedMaximalIdeal_isMaximal ℛ hR₀
  have h𝔐_prime : 𝔐.IsPrime := h𝔐_max.isPrime
  have hhom_le_𝔐 : ∀ Q : Ideal R, Q.IsPrime → Q.IsHomogeneous ℛ → Q ≤ 𝔐 := by
    intro Q hQ hQ_hom x hx
    have hx₀Q : (DirectSum.decompose ℛ x 0 : R) ∈ Q := hQ_hom 0 hx
    obtain ⟨a, ha_eq⟩ := Algebra.mem_bot.mp (hR₀ _ (DirectSum.decompose ℛ x 0).2)
    have ha_mem : a ∈ IsLocalRing.maximalIdeal A := by
      by_contra ha_not
      have hunit : IsUnit (DirectSum.decompose ℛ x 0 : R) := by
        rw [← ha_eq]
        exact (IsLocalRing.notMem_maximalIdeal.mp ha_not).map (algebraMap A R)
      exact hQ.ne_top (Q.eq_top_of_isUnit_mem hx₀Q hunit)
    have hx₀𝔐 : (DirectSum.decompose ℛ x 0 : R) ∈ 𝔐 := by
      change GradedRing.projZeroRingHom' ℛ (DirectSum.decompose ℛ x 0 : R) ∈ 𝔪₀
      have hproj : GradedRing.projZeroRingHom' ℛ (DirectSum.decompose ℛ x 0 : R) = ι₀ a := by
        apply Subtype.ext
        change GradedRing.projZeroRingHom ℛ (DirectSum.decompose ℛ x 0 : R) = algebraMap A R a
        rw [ha_eq]
        exact DirectSum.decompose_of_mem_same ℛ (DirectSum.decompose ℛ x 0).2
      rw [hproj]
      exact Ideal.mem_map_of_mem _ ha_mem
    have hsub : x - GradedRing.projZeroRingHom ℛ x ∈ 𝔐 :=
      HomogeneousIdeal.irrelevant_le_liftGradeZero 𝔪₀
        (HomogeneousIdeal.sub_projZeroRingHom_mem_irrelevant ℛ x)
    simpa using 𝔐.add_mem hsub hx₀𝔐
  have hht_core : ∀ (k : ℕ) (P : Ideal R), P.IsPrime →
      (homogeneousCore ℛ P).height = k → P.height ≤ ((k + 1 : ℕ) : ℕ∞) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P hP hk
      rw [Ideal.height_le_iff]
      intro Q hQ hQP
      have hP_core_prime : (homogeneousCore ℛ P).IsPrime := homogeneousCore_isPrime ℛ hP
      have hQ_core_prime : (homogeneousCore ℛ Q).IsPrime := homogeneousCore_isPrime ℛ hQ
      have hQ_core_le : homogeneousCore ℛ Q ≤ homogeneousCore ℛ P :=
        fun _ hx n ↦ hQP.le (hx n)
      by_cases hcore_eq : homogeneousCore ℛ Q = homogeneousCore ℛ P
      · have hQ_eq_core : Q = homogeneousCore ℛ P := by
          refine le_antisymm ?_ (hcore_eq ▸ homogeneousCore_le ℛ Q)
          by_contra hnot
          have hlt1 : homogeneousCore ℛ P < Q :=
            lt_of_le_of_ne (hcore_eq ▸ homogeneousCore_le ℛ Q) (fun h ↦ hnot h.symm.le)
          exact not_exists_lt_lt_of_homogeneousCore_eq ℛ hP_core_prime hQ hP
            hlt1 hQP (by
              ext x
              exact ⟨fun hx n ↦ homogeneousCore_le ℛ P (hx n),
                fun hx n ↦ homogeneousCore_isHomogeneous ℛ P n hx⟩)
        rw [hQ_eq_core, hk]
        exact_mod_cast Nat.lt_succ_self k
      · have hcore_lt : homogeneousCore ℛ Q < homogeneousCore ℛ P :=
          lt_of_le_of_ne hQ_core_le hcore_eq
        have hcore_ht_le : (homogeneousCore ℛ Q).height + 1 ≤ (homogeneousCore ℛ P).height :=
          Ideal.height_add_one_le_of_lt_of_isPrime hcore_lt
        rw [hk] at hcore_ht_le
        have hQ_ne_top : (homogeneousCore ℛ Q).height ≠ ⊤ :=
          Ideal.height_ne_top hQ_core_prime.ne_top
        let k' : ℕ := (homogeneousCore ℛ Q).height.toNat
        have hk' : (homogeneousCore ℛ Q).height = k' := (ENat.natCast_toNat hQ_ne_top).symm
        have hk'_lt : k' < k := by
          rw [hk'] at hcore_ht_le
          have h1 : ((k' + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by simpa [Nat.cast_add] using hcore_ht_le
          exact_mod_cast h1
        have hQ_le := ih k' hk'_lt Q hQ hk'
        have hk'_succ : ((k' + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk'_lt
        exact lt_of_le_of_lt (hQ_le.trans hk'_succ) (by exact_mod_cast Nat.lt_succ_self k)
  refine le_antisymm ?_ (Ideal.height_le_ringKrullDim_of_ne_top h𝔐_max.ne_top)
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro P hP
  have hP_prime : P.IsPrime := hP.isPrime
  let H := homogeneousCore ℛ P
  have hH_prime : H.IsPrime := homogeneousCore_isPrime ℛ hP_prime
  have hH_le_𝔐 : H ≤ 𝔐 := hhom_le_𝔐 H hH_prime (homogeneousCore_isHomogeneous ℛ P)
  by_cases hP_eq_H : P = H
  · have hP_eq_𝔐 : P = 𝔐 := hP.eq_of_le h𝔐_max.ne_top (hP_eq_H ▸ hH_le_𝔐)
    rw [hP_eq_𝔐]
  · have hH_lt_𝔐 : H < 𝔐 := lt_of_le_of_ne hH_le_𝔐 fun heq ↦ hP_eq_H (by
      have h𝔐_eq_P : 𝔐 = P := h𝔐_max.eq_of_le hP.ne_top (heq ▸ homogeneousCore_le ℛ P)
      rw [← h𝔐_eq_P, heq])
    have hH_ne_top : H.height ≠ ⊤ := Ideal.height_ne_top hH_prime.ne_top
    let k : ℕ := H.height.toNat
    have hk : H.height = k := (ENat.natCast_toNat hH_ne_top).symm
    have hP_le : P.height ≤ ((k + 1 : ℕ) : ℕ∞) := hht_core k P hP_prime hk
    have hH_le_𝔐_ht : H.height + 1 ≤ 𝔐.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hH_lt_𝔐
    rw [hk] at hH_le_𝔐_ht
    have hk_succ : ((k + 1 : ℕ) : ℕ∞) ≤ 𝔐.height := by simpa [Nat.cast_add] using hH_le_𝔐_ht
    exact WithBot.coe_le_coe.mpr (hP_le.trans hk_succ)

end GradedKrullDim

end Papers.arxiv_2401_02751
