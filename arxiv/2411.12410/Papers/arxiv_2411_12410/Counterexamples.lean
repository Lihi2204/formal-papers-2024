module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasief Khlaif, Mohammad Saleh, "Further
   Notes on Tightness", arXiv:2411.12410, https://arxiv.org/abs/2411.12410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.CEPRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Papers.arxiv_2411_12410.BasicProperties

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Counterexamples Over `ZMod 4`: Infinite Goldie Dimension and Lemma 4.7

Constructs genuine module-theoretic counterexamples and non-vacuity witnesses over the finite
commutative Artinian, Noetherian, q.f.d., CEP ring `ZMod 4` for Nasief Khlaif and Mohammad Saleh,
*Further Notes on Tightness* (`arXiv:2411.12410`), verified unconditionally under standard Lean
axioms.

## Main declarations

* `counterexample_inf_goldie_dim`, `counterexample_inf_goldie_dim_right`: over `ZMod 4`, the
  infinite direct sum `M = ℕ →₀ ↥(Ideal.span {2})` has injective envelope `ℕ →₀ ZMod 4` (a direct
  sum of indecomposable modules) and is essentially tight and quasi tight, yet is neither tight
  nor weakly injective (refuting Proposition 3.1, Corollaries 3.2--3.4, Theorems 3.7--3.8,
  Theorem 3.11(2,3), and Theorem 4.25(3,4) without finite Goldie dimension).
* `counterexample_lem_4_7`, `counterexample_lem_4_7_right`: over `ZMod 4`, the module
  `M = ↥(Ideal.span {2}) × (ℕ →₀ ZMod 4)` is `N`-tight and quasi `N`-tight for `N = ℕ →₀ ZMod 4`,
  yet the essential embedding `N ⧸ ⊥ → E(M)` admits no factorization through an injective map
  `M → E(M)` (refuting Lemma 4.7 `(1) → (3)`).
* `witness_nonvacuous_zmod_four`, `witness_nonvacuous_zmod_four_right`: non-vacuity witnesses on
  the nontrivial non-semisimple commutative Artinian, Noetherian, q.f.d., CEP ring `ZMod 4`.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Section 3 (Proposition 3.1, Corollaries 3.2--3.4, Theorems 3.7--3.8, Theorem 3.11):
    `counterexample_inf_goldie_dim`, `counterexample_inf_goldie_dim_right`.
  * Section 4.1 (Lemma 4.7): `counterexample_lem_4_7`, `counterexample_lem_4_7_right`.
-/

public section

namespace Papers.arxiv_2411_12410

universe u v

/-! ### General Helpers on Finite Rings and `ZMod 4`-Isomorphic Rings -/

private lemma isLeftQfd_of_finite (A : Type u) [Ring A] [Finite A] : IsLeftQfd A := by
  rw [isLeftQfd_iff]
  intro I
  have : Finite (A ⧸ I) := Finite.of_surjective _ (Submodule.mkQ_surjective I)
  have hfin : (TauCeti.socle A (A ⧸ I) : Set (A ⧸ I)).Finite := Set.toFinite _
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset, Submodule.span_eq]⟩

private lemma isNoetherianRing_of_finite (A : Type u) [Ring A] [Finite A] :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff]
  refine ⟨fun I ↦ ?_⟩
  have hfin : (I : Set A).Finite := Set.toFinite _
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset, Submodule.span_eq]⟩

private def zmodFourOpRingEquiv : ZMod 4 ≃+* (ZMod 4)ᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_mul' a b := congrArg MulOpposite.op (mul_comm a b)
  map_add' _ _ := rfl

private lemma isIndecomposableModule_of_isUniform_ce {A : Type u} {M : Type v} [Ring A]
    [AddCommGroup M] [Module A M] (hM : Module.IsUniform A M) :
    TauCeti.IsIndecomposableModule A M := by
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine ⟨hM.nontrivial, fun N P hNP ↦ ?_⟩
  by_contra! h
  exact (Module.isUniform_iff_not_disjoint.mp hM).2 h.1 h.2 hNP.disjoint

private lemma zmod_four_equiv_mul_comm {R : Type} [Ring R] (e : ZMod 4 ≃+* R) (a b : R) :
    a * b = b * a := by
  calc a * b = e (e.symm a) * e (e.symm b) := by simp
    _ = e (e.symm a * e.symm b) := (map_mul e _ _).symm
    _ = e (e.symm b * e.symm a) := by rw [mul_comm]
    _ = e (e.symm b) * e (e.symm a) := map_mul e _ _
    _ = b * a := by simp

private lemma zmod_four_equiv_cases {R : Type} [Ring R] (e : ZMod 4 ≃+* R) (r : R) :
    r = 0 ∨ r = 1 ∨ r = e 2 ∨ r = e 3 := by
  have h : e.symm r = 0 ∨ e.symm r = 1 ∨ e.symm r = 2 ∨ e.symm r = 3 := by
    match e.symm r with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  rcases h with h0 | h1 | h2 | h3
  · left; rw [← e.apply_symm_apply r, h0, map_zero]
  · right; left; rw [← e.apply_symm_apply r, h1, map_one]
  · right; right; left; rw [← e.apply_symm_apply r, h2]
  · right; right; right; rw [← e.apply_symm_apply r, h3]

private lemma zmod_four_equiv_two_ne_zero {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    e 2 ≠ 0 := by
  intro h
  have h2 : (2 : ZMod 4) = 0 := by
    calc (2 : ZMod 4) = e.symm (e 2) := (e.symm_apply_apply 2).symm
      _ = e.symm 0 := by rw [h]
      _ = 0 := map_zero e.symm
  revert h2; decide

private lemma zmod_four_equiv_two_mul_two {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    e 2 * e 2 = 0 := by
  rw [← map_mul]
  have : (2 : ZMod 4) * 2 = 0 := by decide
  rw [this, map_zero]

private lemma zmod_four_equiv_two_mul_three {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    e 2 * e 3 = e 2 := by
  rw [← map_mul]
  have : (2 : ZMod 4) * 3 = 2 := by decide
  rw [this]

private lemma zmod_four_equiv_two_mul_eq_zero_iff {R : Type} [Ring R] (e : ZMod 4 ≃+* R)
    (r : R) : e 2 * r = 0 ↔ r = 0 ∨ r = e 2 := by
  constructor
  · intro h
    rcases zmod_four_equiv_cases e r with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [mul_one] at h; exact absurd h (zmod_four_equiv_two_ne_zero e)
    · exact Or.inr rfl
    · rw [zmod_four_equiv_two_mul_three e] at h
      exact absurd h (zmod_four_equiv_two_ne_zero e)
  · rintro (rfl | rfl)
    · exact mul_zero (e 2)
    · exact zmod_four_equiv_two_mul_two e

private lemma zmod_four_equiv_ideal_cases {R : Type} [Ring R] (e : ZMod 4 ≃+* R) (I : Ideal R) :
    I = ⊥ ∨ I = Ideal.span ({e 2} : Set R) ∨ I = ⊤ := by
  by_cases h1 : (1 : R) ∈ I
  · exact Or.inr (Or.inr (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one))
  · by_cases h3 : e 3 ∈ I
    · exfalso
      apply h1
      have hmul : e 3 * e 3 ∈ I := I.mul_mem_left (e 3) h3
      have h33 : e 3 * e 3 = 1 := by
        rw [← map_mul]
        have : (3 : ZMod 4) * 3 = 1 := by decide
        rw [this, map_one]
      rwa [h33] at hmul
    · by_cases h2 : e 2 ∈ I
      · right; left
        apply le_antisymm
        · intro x hx
          rcases zmod_four_equiv_cases e x with rfl | rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact absurd hx h1
          · exact Ideal.mem_span_singleton_self (e 2)
          · exact absurd hx h3
        · rw [Ideal.span_singleton_le_iff_mem]
          exact h2
      · left
        apply le_antisymm
        · intro x hx
          rcases zmod_four_equiv_cases e x with rfl | rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact absurd hx h1
          · exact absurd hx h2
          · exact absurd hx h3
        · exact bot_le

private lemma zmod_four_equiv_mem_span_two_iff {R : Type} [Ring R] (e : ZMod 4 ≃+* R) (x : R) :
    x ∈ Ideal.span ({e 2} : Set R) ↔ x = 0 ∨ x = e 2 := by
  constructor
  · intro hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change r * e 2 = 0 ∨ r * e 2 = e 2
    rcases zmod_four_equiv_cases e r with rfl | rfl | rfl | rfl
    · exact Or.inl (zero_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inl (zmod_four_equiv_two_mul_two e)
    · right
      rw [← map_mul]
      have : (3 : ZMod 4) * 2 = 2 := by decide
      rw [this]
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.mem_span_singleton_self (e 2)

private lemma baer_of_zmod_four_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    Module.Baer R R := by
  intro I g
  rcases zmod_four_equiv_ideal_cases e I with rfl | rfl | rfl
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hx0 : (⟨x, hx⟩ : (⊥ : Ideal R)) = 0 := Subtype.ext ((Submodule.mem_bot R).mp hx)
    rw [hx0, map_zero, LinearMap.zero_apply]
  · let t2 : Ideal.span ({e 2} : Set R) := ⟨e 2, Ideal.mem_span_singleton_self (e 2)⟩
    have hmul0 : e 2 * g t2 = 0 := by
      have hsmul : (e 2) • t2 = 0 := Subtype.ext (zmod_four_equiv_two_mul_two e)
      calc e 2 * g t2 = (e 2) • g t2 := rfl
        _ = g ((e 2) • t2) := (g.map_smul (e 2) t2).symm
        _ = g 0 := by rw [hsmul]
        _ = 0 := map_zero g
    rcases (zmod_four_equiv_two_mul_eq_zero_iff e (g t2)).mp hmul0 with hg0 | hg2
    · refine ⟨0, fun x hx ↦ ?_⟩
      rcases (zmod_four_equiv_mem_span_two_iff e x).mp hx with rfl | rfl
      · change (0 : R) = g 0; exact (map_zero g).symm
      · exact hg0.symm
    · refine ⟨LinearMap.id, fun x hx ↦ ?_⟩
      rcases (zmod_four_equiv_mem_span_two_iff e x).mp hx with rfl | rfl
      · change (0 : R) = g 0; exact (map_zero g).symm
      · exact hg2.symm
  · refine ⟨LinearMap.mulRight R (g ⟨1, trivial⟩), fun x hx ↦ ?_⟩
    have hx1 : (⟨x, hx⟩ : (⊤ : Ideal R)) = x • ⟨1, trivial⟩ := Subtype.ext (mul_one x).symm
    rw [hx1, g.map_smul]
    rfl

private lemma injective_of_zmod_four_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    Module.Injective R R :=
  (baer_of_zmod_four_equiv e).injective

private lemma baer_finsupp_of_zmod_four_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    Module.Baer R (ℕ →₀ R) := by
  classical
  have : Finite R := Finite.of_equiv (ZMod 4) e.toEquiv
  intro I g
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset ℕ := Finset.univ.biUnion fun x : I ↦ (g x).support
  have hcoord : ∀ n : ℕ, ∃ fn : R →ₗ[R] R, ∀ (x : R) (hx : x ∈ I), fn x = (g ⟨x, hx⟩) n :=
    fun n ↦ baer_of_zmod_four_equiv e I ((Finsupp.lapply n) ∘ₗ g)
  choose fn hfn using hcoord
  let c : ℕ →₀ R := ∑ n ∈ S, Finsupp.single n (fn n 1)
  refine ⟨LinearMap.toSpanSingleton R (ℕ →₀ R) c, fun x hx ↦ ?_⟩
  ext n
  simp only [LinearMap.toSpanSingleton_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    c, Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hn : n ∈ S
  · rw [Finset.sum_eq_single n (fun m _ hmn ↦ Finsupp.single_eq_of_ne (Ne.symm hmn))
      (fun h ↦ absurd hn h), Finsupp.single_eq_same]
    have h1 : fn n x = x * fn n 1 := by
      simpa using (fn n).map_smul x 1
    rw [← h1, hfn n x hx]
  · rw [Finset.sum_eq_zero fun m hm ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hn hm),
      mul_zero]
    by_contra hgn
    exact hn (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _,
      Finsupp.mem_support_iff.mpr (Ne.symm hgn)⟩)

private lemma injective_finsupp_of_zmod_four_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    Module.Injective R (ℕ →₀ R) :=
  (baer_finsupp_of_zmod_four_equiv e).injective

private lemma isUniform_self_of_zmod_four_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    Module.IsUniform R R := by
  have _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have _ : Nontrivial R := e.injective.nontrivial
  rw [Module.isUniform_iff_inf_ne_bot]
  refine ⟨inferInstance, fun I J hI hJ hIJ ↦ ?_⟩
  have h2I : e 2 ∈ I := by
    rcases zmod_four_equiv_ideal_cases e I with rfl | rfl | rfl
    · exact absurd rfl hI
    · exact Ideal.mem_span_singleton_self (e 2)
    · trivial
  have h2J : e 2 ∈ J := by
    rcases zmod_four_equiv_ideal_cases e J with rfl | rfl | rfl
    · exact absurd rfl hJ
    · exact Ideal.mem_span_singleton_self (e 2)
    · trivial
  have hmem : e 2 ∈ I ⊓ J := ⟨h2I, h2J⟩
  rw [hIJ, Submodule.mem_bot] at hmem
  exact zmod_four_equiv_two_ne_zero e hmem

private lemma isEssential_span_two_of_zmod_four_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    TauCeti.IsEssential (Ideal.span ({e 2} : Set R)) := by
  apply (isUniform_self_of_zmod_four_equiv e).isEssential_of_ne_bot
  intro hbot
  have hmem : e 2 ∈ Ideal.span ({e 2} : Set R) := Ideal.mem_span_singleton_self (e 2)
  rw [hbot, Submodule.mem_bot] at hmem
  exact zmod_four_equiv_two_ne_zero e hmem

/-! ### Counterexample 1: Infinite Goldie Dimension over `ZMod 4` -/

private lemma isInjectiveEnvelope_finsupp_span_two {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    TauCeti.IsInjectiveEnvelope
      (Finsupp.mapRange.linearMap (Ideal.span ({e 2} : Set R)).subtype :
        (ℕ →₀ ↥(Ideal.span ({e 2} : Set R))) →ₗ[R] (ℕ →₀ R)) := by
  classical
  let J : Ideal R := Ideal.span ({e 2} : Set R)
  let ι : (ℕ →₀ ↥J) →ₗ[R] (ℕ →₀ R) := Finsupp.mapRange.linearMap J.subtype
  refine ⟨injective_finsupp_of_zmod_four_equiv e, ?_, ?_⟩
  · intro f g hfg
    ext n
    have hn : (f n : R) = (g n : R) := congrArg (fun h : ℕ →₀ R ↦ h n) hfg
    exact hn
  · rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx
    by_cases hall : ∀ m : ℕ, x m ∈ J
    · let y : ℕ →₀ ↥J := ∑ m ∈ x.support, Finsupp.single m ⟨x m, hall m⟩
      have hιy : ι y = x := by
        ext m
        simp only [ι, y, map_sum, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
          Submodule.coe_subtype, Finsupp.coe_finsetSum, Finset.sum_apply]
        by_cases hm : m ∈ x.support
        · rw [Finset.sum_eq_single m (fun k _ hkm ↦ Finsupp.single_eq_of_ne (Ne.symm hkm))
            (fun h ↦ absurd hm h), Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun k hk ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hm hk)]
          exact (Finsupp.notMem_support_iff.mp hm).symm
      exact ⟨1, ⟨y, by rw [hιy, one_smul]⟩, by simpa using hx⟩
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      let y : ℕ →₀ ↥J :=
        ∑ m ∈ x.support, Finsupp.single m ⟨e 2 * x m, by
          rw [zmod_four_equiv_mul_comm e]
          exact J.smul_mem (x m) (Ideal.mem_span_singleton_self (e 2))⟩
      have hιy : ι y = (e 2) • x := by
        ext m
        simp only [ι, y, map_sum, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
          Submodule.coe_subtype, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hm : m ∈ x.support
        · rw [Finset.sum_eq_single m (fun j _ hjm ↦ Finsupp.single_eq_of_ne (Ne.symm hjm))
            (fun h ↦ absurd hm h), Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hm hj),
            Finsupp.notMem_support_iff.mp hm, mul_zero]
      have hne0 : (e 2) • x ≠ 0 := by
        intro h0
        have hk0 : e 2 * x k = 0 := by
          simpa using congrArg (fun h : ℕ →₀ R ↦ h k) h0
        rcases (zmod_four_equiv_two_mul_eq_zero_iff e (x k)).mp hk0 with hxk0 | hxk2
        · exact hk (hxk0 ▸ J.zero_mem)
        · exact hk (hxk2 ▸ Ideal.mem_span_singleton_self (e 2))
      exact ⟨e 2, ⟨y, hιy⟩, hne0⟩

private lemma isDirectSumOfIndecomposables_of_finsupp_equiv {R : Type} [Ring R]
    (e : ZMod 4 ≃+* R) {E : Type} [AddCommGroup E] [Module R E] (φ : (ℕ →₀ R) ≃ₗ[R] E) :
    IsDirectSumOfIndecomposables R E := by
  classical
  rw [isDirectSumOfIndecomposables_def]
  let F : ℕ → Submodule R E := fun n ↦ LinearMap.range (φ.toLinearMap ∘ₗ Finsupp.lsingle n)
  have hindec_R : TauCeti.IsIndecomposableModule R R :=
    isIndecomposableModule_of_isUniform_ce (isUniform_self_of_zmod_four_equiv e)
  refine ⟨ℕ, F, ?_, ?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff_inf_le]
    rintro y ⟨⟨r, rfl⟩, hy⟩
    let ev : E →ₗ[R] R := (Finsupp.lapply (R := R) i) ∘ₗ φ.symm.toLinearMap
    have hle : (⨆ (j : ℕ) (_ : j ≠ i), F j) ≤ LinearMap.ker ev := by
      refine iSup₂_le fun j hji ↦ ?_
      rintro _ ⟨s, rfl⟩
      change (φ.symm (φ (Finsupp.single j s))) i = 0
      rw [φ.symm_apply_apply]
      exact Finsupp.single_eq_of_ne hji.symm
    have hr0 : r = 0 := by
      have hker : φ (Finsupp.lsingle i r) ∈ LinearMap.ker ev := hle hy
      simpa [ev] using hker
    rw [hr0, map_zero]
    exact Submodule.zero_mem _
  · rw [eq_top_iff]
    intro y _
    let x : ℕ →₀ R := φ.symm y
    have hx : x = ∑ n ∈ x.support, Finsupp.lsingle (R := R) n (x n) := by
      ext m
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.lsingle_apply]
      by_cases hm : m ∈ x.support
      · rw [Finset.sum_eq_single m (fun k _ hkm ↦ Finsupp.single_eq_of_ne (Ne.symm hkm))
          (fun h ↦ absurd hm h), Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero fun k hk ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hm hk)]
        exact Finsupp.notMem_support_iff.mp hm
    have hy : y = ∑ n ∈ x.support, φ (Finsupp.lsingle (R := R) n (x n)) := by
      calc y = φ x := (φ.apply_symm_apply y).symm
        _ = φ (∑ n ∈ x.support, Finsupp.lsingle (R := R) n (x n)) := congrArg φ hx
        _ = ∑ n ∈ x.support, φ (Finsupp.lsingle (R := R) n (x n)) := map_sum φ _ _
    rw [hy]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨x n, rfl⟩
  · intro n
    have hinj : Function.Injective (φ.toLinearMap ∘ₗ Finsupp.lsingle n : R →ₗ[R] E) := by
      refine φ.injective.comp fun a b hab ↦ ?_
      simpa using congrArg (fun f : ℕ →₀ R ↦ f n) hab
    exact hindec_R.of_linearEquiv (LinearEquiv.ofInjective _ hinj)

private lemma counterexample_inf_goldie_dim_of_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    let J : Ideal R := Ideal.span ({e 2} : Set R)
    let M := ℕ →₀ ↥J
    HasIndecomposableEnvelope R M ∧
      IsEssentiallyTight R M ∧
      IsQuasiTight R M ∧
      ¬ IsTight R M ∧
      ¬ IsWeaklyInjective R M ∧
      ¬ Module.HasFiniteGoldieDim R M := by
  classical
  intro J M
  have : Finite R := Finite.of_equiv (ZMod 4) e.toEquiv
  have hι : TauCeti.IsInjectiveEnvelope (Finsupp.mapRange.linearMap J.subtype : M →ₗ[R] (ℕ →₀ R)) :=
    isInjectiveEnvelope_finsupp_span_two e
  have hEnv : HasIndecomposableEnvelope R M := by
    rw [hasIndecomposableEnvelope_def]
    intro E _ _ ε hε
    obtain ⟨φ, _⟩ := hι.exists_linearEquiv hε
    exact isDirectSumOfIndecomposables_of_finsupp_equiv e φ
  have hEss : IsEssentiallyTight R M := by
    rw [isEssentiallyTight_def]
    intro N _ _ _
    rw [isRelEssentiallyTight_iff_of_isInjectiveEnvelope hι]
    intro K ⟨f, hf⟩
    exfalso
    obtain ⟨m, L, ⟨eN⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
    have : Finite ((Fin m → R) ⧸ L) := Finite.of_surjective _ (Submodule.mkQ_surjective L)
    have : Finite N := Finite.of_equiv _ eN.toEquiv
    have : Finite (N ⧸ K) := Finite.of_surjective _ (Submodule.mkQ_surjective K)
    let _ : Fintype (N ⧸ K) := Fintype.ofFinite (N ⧸ K)
    let S : Finset ℕ := Finset.univ.biUnion fun q : N ⧸ K ↦ (f q).support
    let n₀ : ℕ := S.sup id + 1
    have hn₀ : n₀ ∉ S := fun hmem ↦ by
      have hle : n₀ ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    let z : ℕ →₀ R := Finsupp.single n₀ 1
    have hz0 : z ≠ 0 := by
      intro h0
      have h10 : (1 : R) = 0 := by simpa [z] using congrArg (fun g : ℕ →₀ R ↦ g n₀) h0
      have _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
      have _ : Nontrivial R := e.injective.nontrivial
      exact one_ne_zero h10
    obtain ⟨r, ⟨q, hq⟩, hrz0⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range) z hz0
    apply hrz0
    ext k
    by_cases hk : k = n₀
    · subst hk
      have hfq0 : (f q) n₀ = 0 := by
        by_contra hne
        exact hn₀ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _,
          Finsupp.mem_support_iff.mpr hne⟩)
      have := congrArg (fun g : ℕ →₀ R ↦ g n₀) hq
      simpa [hfq0] using this.symm
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, z]
      exact mul_eq_zero_of_right r (Finsupp.single_eq_of_ne fun h ↦ hk h)
  have hQuasi : IsQuasiTight R M := hEss.isQuasiTight
  have hnotTight : ¬ IsTight R M := by
    intro hT
    have hRel := (isRelTight_iff_of_isInjectiveEnvelope hι).mp (hT.rel (N := R)) ⊥
    let q0 : (R ⧸ (⊥ : Ideal R)) ≃ₗ[R] R := Submodule.quotEquivOfEqBot ⊥ rfl
    have hls0 : Function.Injective (Finsupp.lsingle 0 : R →ₗ[R] ℕ →₀ R) := fun a b hab ↦ by
      simpa using congrArg (fun g : ℕ →₀ R ↦ g 0) hab
    have hinj0 : Function.Injective ((Finsupp.lsingle 0 : R →ₗ[R] ℕ →₀ R) ∘ₗ q0.toLinearMap) :=
      hls0.comp q0.injective
    obtain ⟨g, hg⟩ := hRel ⟨(Finsupp.lsingle 0 : R →ₗ[R] ℕ →₀ R) ∘ₗ q0.toLinearMap, hinj0⟩
    have h2g : g (Submodule.Quotient.mk (e 2)) = 0 := by
      have hmk : (Submodule.Quotient.mk (e 2) : R ⧸ (⊥ : Ideal R)) =
          (e 2) • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hmk, g.map_smul]
      ext n
      change e 2 * ((g (Submodule.Quotient.mk 1)) n : R) = 0
      rcases (zmod_four_equiv_mem_span_two_iff e ((g (Submodule.Quotient.mk 1)) n : R)).mp
        ((g (Submodule.Quotient.mk 1)) n).2 with h0 | h2
      · rw [h0, mul_zero]
      · rw [h2, zmod_four_equiv_two_mul_two e]
    have hmk0 : (Submodule.Quotient.mk (e 2) : R ⧸ (⊥ : Ideal R)) = 0 :=
      hg (h2g.trans (map_zero g).symm)
    have he2 : e 2 = 0 := (Submodule.mem_bot R).mp ((Submodule.Quotient.mk_eq_zero _).mp hmk0)
    exact zmod_four_equiv_two_ne_zero e he2
  have hnotWeak : ¬ IsWeaklyInjective R M := fun hW ↦ hnotTight hW.isTight
  have hnotFinGoldie : ¬ Module.HasFiniteGoldieDim R M := by
    rw [Module.hasFiniteGoldieDim_iff]
    push Not
    let U : ℕ → Submodule R M := fun n ↦ LinearMap.range (Finsupp.lsingle n : ↥J →ₗ[R] M)
    refine ⟨U, fun n hbot ↦ ?_, ?_⟩
    · let t2 : ↥J := ⟨e 2, Ideal.mem_span_singleton_self (e 2)⟩
      have hmem : Finsupp.lsingle n t2 ∈ U n := ⟨t2, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 : t2 = 0 := by
        have hm := congrArg (fun m : M ↦ m n) hmem
        rwa [Finsupp.lsingle_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hm
      exact zmod_four_equiv_two_ne_zero e (congrArg Subtype.val h0)
    · rw [iSupIndep_def]
      intro i
      rw [disjoint_iff_inf_le]
      rintro y ⟨⟨a, rfl⟩, hy⟩
      let ev : M →ₗ[R] ↥J := Finsupp.lapply i
      have hle : (⨆ (j : ℕ) (_ : j ≠ i), U j) ≤ LinearMap.ker ev := by
        refine iSup₂_le fun j hji ↦ ?_
        rintro _ ⟨b, rfl⟩
        exact Finsupp.single_eq_of_ne hji.symm
      have ha0 : a = 0 := by
        have hker : (Finsupp.lsingle i a : M) ∈ LinearMap.ker ev := hle hy
        simpa [ev] using hker
      rw [ha0, map_zero]
      exact Submodule.zero_mem _
  exact ⟨hEnv, hEss, hQuasi, hnotTight, hnotWeak, hnotFinGoldie⟩

/-- **Counterexample 1 (Infinite Goldie Dimension over `ZMod 4`, Left-Module Form)**:
Over the finite commutative Artinian, Noetherian, q.f.d. ring `ZMod 4`, the infinite direct sum
`M = ℕ →₀ ↥(Ideal.span {2})` has injective envelope `ℕ →₀ ZMod 4` decomposing as a direct sum of
indecomposable modules, and is essentially tight and quasi tight, yet is neither tight nor weakly
injective (refuting Proposition 3.1, Corollaries 3.2--3.4, Theorems 3.7--3.8, Theorem 3.11(2,3), and
Theorem 4.25(3,4) without finite Goldie dimension). -/
theorem counterexample_inf_goldie_dim :
    IsArtinianRing (ZMod 4) ∧
      IsNoetherianRing (ZMod 4) ∧
      IsLeftQfd (ZMod 4) ∧
      IsRightQfd (ZMod 4) ∧
      HasIndecomposableEnvelope (ZMod 4)
        (ℕ →₀ ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) ∧
      IsEssentiallyTight (ZMod 4)
        (ℕ →₀ ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) ∧
      IsQuasiTight (ZMod 4)
        (ℕ →₀ ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) ∧
      ¬ IsTight (ZMod 4)
        (ℕ →₀ ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) ∧
      ¬ IsWeaklyInjective (ZMod 4)
        (ℕ →₀ ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) ∧
      ¬ Module.HasFiniteGoldieDim (ZMod 4)
        (ℕ →₀ ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))) := by
  have _ : Finite (ZMod 4)ᵐᵒᵖ := Finite.of_equiv (ZMod 4) MulOpposite.opEquiv
  obtain ⟨hEnv, hEss, hQuasi, hnotT, hnotW, hnotFG⟩ :=
    counterexample_inf_goldie_dim_of_equiv (RingEquiv.refl (ZMod 4))
  exact ⟨inferInstance, inferInstance, isLeftQfd_of_finite (ZMod 4),
    (isRightQfd_iff_isLeftQfd_mulOpposite (ZMod 4)).mpr (isLeftQfd_of_finite (ZMod 4)ᵐᵒᵖ),
    hEnv, hEss, hQuasi, hnotT, hnotW, hnotFG⟩

/-- **Counterexample 1 (Right-Module Form over `(ZMod 4)ᵐᵒᵖ`)**:
Right-module counterpart of `counterexample_inf_goldie_dim`, matching the right-module convention
of `arXiv:2411.12410`. -/
theorem counterexample_inf_goldie_dim_right :
    IsArtinianRing (ZMod 4)ᵐᵒᵖ ∧
      IsNoetherianRing (ZMod 4)ᵐᵒᵖ ∧
      IsRightQfd (ZMod 4) ∧
      HasIndecomposableEnvelope (ZMod 4)ᵐᵒᵖ
        (ℕ →₀ ↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ))) ∧
      IsEssentiallyTight (ZMod 4)ᵐᵒᵖ
        (ℕ →₀ ↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ))) ∧
      IsQuasiTight (ZMod 4)ᵐᵒᵖ
        (ℕ →₀ ↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ))) ∧
      ¬ IsTight (ZMod 4)ᵐᵒᵖ
        (ℕ →₀ ↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ))) ∧
      ¬ IsWeaklyInjective (ZMod 4)ᵐᵒᵖ
        (ℕ →₀ ↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ))) ∧
      ¬ Module.HasFiniteGoldieDim (ZMod 4)ᵐᵒᵖ
        (ℕ →₀ ↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ))) := by
  have _ : Finite (ZMod 4)ᵐᵒᵖ := Finite.of_equiv (ZMod 4) MulOpposite.opEquiv
  obtain ⟨hEnv, hEss, hQuasi, hnotT, hnotW, hnotFG⟩ :=
    counterexample_inf_goldie_dim_of_equiv zmodFourOpRingEquiv
  exact ⟨zmodFourOpRingEquiv.isArtinianRing, isNoetherianRing_of_finite (ZMod 4)ᵐᵒᵖ,
    (isRightQfd_iff_isLeftQfd_mulOpposite (ZMod 4)).mpr (isLeftQfd_of_finite (ZMod 4)ᵐᵒᵖ),
    hEnv, hEss, hQuasi, hnotT, hnotW, hnotFG⟩

/-! ### Counterexample 2: Refutation of Lemma 4.7 `(1) → (3)` -/

private lemma mapDomain_succ_apply {R : Type u} [AddCommMonoid R] (x : ℕ →₀ R) (k : ℕ) :
    Finsupp.mapDomain Nat.succ x (k + 1) = x k := by
  classical
  rw [Finsupp.mapDomain_apply Nat.succ x (k + 1), Finsupp.sum]
  by_cases hk : k ∈ x.support
  · rw [Finset.sum_eq_single k
      (fun a _ ha ↦ Finsupp.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr (Ne.symm ha)))
      (fun h ↦ absurd hk h), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero
      (fun a ha ↦ Finsupp.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr (by rintro rfl; exact hk ha))),
      Finsupp.notMem_support_iff.mp hk]

private noncomputable def finsuppSuccSplitEquiv (R : Type u) [Ring R] :
    (ℕ →₀ R) ≃ₗ[R] (R × (ℕ →₀ R)) where
  toFun f := (f 0, Finsupp.comapDomain Nat.succ f Nat.succ_injective.injOn)
  invFun p := Finsupp.single 0 p.1 + Finsupp.mapDomain Nat.succ p.2
  left_inv f := by
    ext n
    cases n with
    | zero =>
      simp [Finsupp.mapDomain_of_notMem_range]
    | succ k =>
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Nat.succ_ne_zero k),
        zero_add, mapDomain_succ_apply, Finsupp.comapDomain_apply]
  right_inv := fun ⟨r, g⟩ ↦ by
    ext
    · simp [Finsupp.mapDomain_of_notMem_range]
    · rename_i k
      rw [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Nat.succ_ne_zero k), zero_add, mapDomain_succ_apply]
  map_add' f g := by
    ext
    · rfl
    · simp
  map_smul' c f := by
    ext
    · rfl
    · simp

private lemma counterexample_lem_4_7_of_equiv {R : Type} [Ring R] (e : ZMod 4 ≃+* R) :
    let J : Ideal R := Ideal.span ({e 2} : Set R)
    let M := ↥J × (ℕ →₀ R)
    let N := ℕ →₀ R
    IsRelTight R M N ∧
      IsRelQuasiTight R M N ∧
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E) (ε : M →ₗ[R] E),
        TauCeti.IsInjectiveEnvelope ε ∧
        ∃ (K : Submodule R N) (h : (N ⧸ K) →ₗ[R] E),
          IsEssentialEmbedding h ∧
          ¬ ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
            Function.Injective σ ∧ Function.Injective g ∧ σ ∘ₗ g = h := by
  classical
  intro J M N
  have hInjR : Module.Injective R R := injective_of_zmod_four_equiv e
  have hInjN : Module.Injective R N := injective_finsupp_of_zmod_four_equiv e
  have hεJ : TauCeti.IsInjectiveEnvelope J.subtype :=
    ⟨hInjR, J.subtype_injective, by
      rw [Submodule.range_subtype]; exact isEssential_span_two_of_zmod_four_equiv e⟩
  have hεN : TauCeti.IsInjectiveEnvelope (LinearMap.id : N →ₗ[R] N) :=
    TauCeti.isInjectiveEnvelope_id
  let E := R × N
  let ε : M →ₗ[R] E := LinearMap.prodMap J.subtype LinearMap.id
  have hε : TauCeti.IsInjectiveEnvelope ε := isInjectiveEnvelope_prodMap hεJ hεN
  let eshift : N ≃ₗ[R] E := finsuppSuccSplitEquiv R
  let ιEM : E →ₗ[R] M := LinearMap.inr R ↥J N ∘ₗ eshift.symm.toLinearMap
  have hιEM : Function.Injective ιEM := LinearMap.inr_injective.comp eshift.symm.injective
  have hRelTight : IsRelTight R M N := by
    rw [isRelTight_iff_of_isInjectiveEnvelope hε]
    exact fun K ⟨f, hf⟩ ↦ ⟨ιEM ∘ₗ f, hιEM.comp hf⟩
  refine ⟨hRelTight, hRelTight.isRelQuasiTight, E, inferInstance, inferInstance, ε, hε,
    ⊥, ((Submodule.quotEquivOfEqBot (⊥ : Submodule R N) rfl).trans eshift).toLinearMap,
    isEssentialEmbedding_of_linearEquiv _, ?_⟩
  rintro ⟨σ, g, hσ, _, hcomp⟩
  let eh : (N ⧸ (⊥ : Submodule R N)) ≃ₗ[R] E :=
    (Submodule.quotEquivOfEqBot (⊥ : Submodule R N) rfl).trans eshift
  have hσ_surj : Function.Surjective σ := fun y ↦
    ⟨g (eh.symm y), by
      have := LinearMap.congr_fun hcomp (eh.symm y)
      simpa [eh] using this⟩
  let m₀ : M := (⟨e 2, Ideal.mem_span_singleton_self (e 2)⟩, 0)
  have hm₀_tors : (e 2) • m₀ = 0 := by
    ext
    · change e 2 * e 2 = 0
      exact zmod_four_equiv_two_mul_two e
    · change ((e 2) • (0 : N)) _ = 0
      rw [smul_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hσm₀_tors : (e 2) • σ m₀ = 0 := by
    rw [← σ.map_smul, hm₀_tors, map_zero]
  have hdiv1 : ∃ w₁ : R, e 2 * w₁ = (σ m₀).1 := by
    have h1 : e 2 * (σ m₀).1 = 0 := congrArg Prod.fst hσm₀_tors
    rcases (zmod_four_equiv_two_mul_eq_zero_iff e (σ m₀).1).mp h1 with h0 | h2
    · exact ⟨0, by rw [h0, mul_zero]⟩
    · exact ⟨1, by rw [h2, mul_one]⟩
  have hdiv2 : ∃ w₂ : N, (e 2) • w₂ = (σ m₀).2 := by
    have h2 : (e 2) • (σ m₀).2 = 0 := congrArg Prod.snd hσm₀_tors
    refine ⟨∑ n ∈ (σ m₀).2.support, Finsupp.single n 1, ?_⟩
    ext n
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hn : n ∈ (σ m₀).2.support
    · rw [Finset.sum_eq_single n (fun k _ hkn ↦ Finsupp.single_eq_of_ne (Ne.symm hkn))
        (fun h ↦ absurd hn h), Finsupp.single_eq_same, mul_one]
      have hn0 : e 2 * (σ m₀).2 n = 0 := by
        have h2n := congrArg (fun f : N ↦ f n) h2
        rwa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h2n
      rcases (zmod_four_equiv_two_mul_eq_zero_iff e ((σ m₀).2 n)).mp hn0 with h0 | h2'
      · exact absurd h0 (Finsupp.mem_support_iff.mp hn)
      · exact h2'.symm
    · rw [Finset.sum_eq_zero fun k hk ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hn hk),
        mul_zero]
      exact (Finsupp.notMem_support_iff.mp hn).symm
  obtain ⟨w₁, hw₁⟩ := hdiv1
  obtain ⟨w₂, hw₂⟩ := hdiv2
  obtain ⟨z, hz⟩ := hσ_surj (w₁, w₂)
  have hzm₀ : (e 2) • z = m₀ := hσ (by
    rw [σ.map_smul, hz]
    exact Prod.ext hw₁ hw₂)
  have hz1 : e 2 * (z.1 : R) = e 2 := congrArg (fun p : M ↦ (p.1 : R)) hzm₀
  rcases (zmod_four_equiv_mem_span_two_iff e (z.1 : R)).mp z.1.2 with hz0 | hz2
  · rw [hz0, mul_zero] at hz1
    exact zmod_four_equiv_two_ne_zero e hz1.symm
  · rw [hz2, zmod_four_equiv_two_mul_two e] at hz1
    exact zmod_four_equiv_two_ne_zero e hz1.symm

/-- **Counterexample 2 (Refutation of Lemma 4.7 `(1) → (3)`, Left-Module Form)**:
Over `ZMod 4`, let `M = ↥(Ideal.span {2}) × (ℕ →₀ ZMod 4)` and `N = ℕ →₀ ZMod 4`. Then `M` is both
`N`-tight and quasi `N`-tight, yet for the injective envelope `E(M) = ZMod 4 × (ℕ →₀ ZMod 4)` and
the essential embedding `h : N ⧸ ⊥ →ₗ[ZMod 4] E(M)`, there do not exist injective linear maps
`σ : M →ₗ[ZMod 4] E(M)` and `g : N ⧸ ⊥ →ₗ[ZMod 4] M` with `σ ∘ₗ g = h`. -/
theorem counterexample_lem_4_7 :
    IsRelTight (ZMod 4)
      (↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) × (ℕ →₀ ZMod 4))
      (ℕ →₀ ZMod 4) ∧
    IsRelQuasiTight (ZMod 4)
      (↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) × (ℕ →₀ ZMod 4))
      (ℕ →₀ ZMod 4) ∧
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module (ZMod 4) E)
      (ε : (↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) × (ℕ →₀ ZMod 4)) →ₗ[ZMod 4] E),
      TauCeti.IsInjectiveEnvelope ε ∧
      ∃ (K : Submodule (ZMod 4) (ℕ →₀ ZMod 4))
        (h : ((ℕ →₀ ZMod 4) ⧸ K) →ₗ[ZMod 4] E),
        IsEssentialEmbedding h ∧
        ¬ ∃ (σ : (↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) × (ℕ →₀ ZMod 4)) →ₗ[ZMod 4] E)
            (g : ((ℕ →₀ ZMod 4) ⧸ K) →ₗ[ZMod 4]
              (↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) × (ℕ →₀ ZMod 4))),
          Function.Injective σ ∧ Function.Injective g ∧ σ ∘ₗ g = h :=
  counterexample_lem_4_7_of_equiv (RingEquiv.refl (ZMod 4))

/-- **Counterexample 2 (Right-Module Form over `(ZMod 4)ᵐᵒᵖ`)**:
Right-module counterpart of `counterexample_lem_4_7`, matching the right-module convention of
`arXiv:2411.12410`. -/
theorem counterexample_lem_4_7_right :
    IsRelTight (ZMod 4)ᵐᵒᵖ
      (↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ)) × (ℕ →₀ (ZMod 4)ᵐᵒᵖ))
      (ℕ →₀ (ZMod 4)ᵐᵒᵖ) ∧
    IsRelQuasiTight (ZMod 4)ᵐᵒᵖ
      (↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ)) × (ℕ →₀ (ZMod 4)ᵐᵒᵖ))
      (ℕ →₀ (ZMod 4)ᵐᵒᵖ) ∧
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module (ZMod 4)ᵐᵒᵖ E)
      (ε : (↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ)) ×
        (ℕ →₀ (ZMod 4)ᵐᵒᵖ)) →ₗ[(ZMod 4)ᵐᵒᵖ] E),
      TauCeti.IsInjectiveEnvelope ε ∧
      ∃ (K : Submodule (ZMod 4)ᵐᵒᵖ (ℕ →₀ (ZMod 4)ᵐᵒᵖ))
        (h : ((ℕ →₀ (ZMod 4)ᵐᵒᵖ) ⧸ K) →ₗ[(ZMod 4)ᵐᵒᵖ] E),
        IsEssentialEmbedding h ∧
        ¬ ∃ (σ : (↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ)) ×
              (ℕ →₀ (ZMod 4)ᵐᵒᵖ)) →ₗ[(ZMod 4)ᵐᵒᵖ] E)
            (g : ((ℕ →₀ (ZMod 4)ᵐᵒᵖ) ⧸ K) →ₗ[(ZMod 4)ᵐᵒᵖ]
              (↥(Ideal.span ({MulOpposite.op (2 : ZMod 4)} : Set (ZMod 4)ᵐᵒᵖ)) ×
                (ℕ →₀ (ZMod 4)ᵐᵒᵖ))),
          Function.Injective σ ∧ Function.Injective g ∧ σ ∘ₗ g = h :=
  counterexample_lem_4_7_of_equiv zmodFourOpRingEquiv

/-! ### Non-Vacuity Witnesses over the Nontrivial Non-Semisimple CEP Ring `ZMod 4` -/

/-- Non-vacuity witness (left-module form): `ZMod 4` is a nontrivial, non-semisimple, commutative
Artinian, Noetherian, q.f.d., left CEP ring on which `ZMod 4` itself is uniform, indecomposable,
injective, weakly injective, tight, essentially tight, quasi tight, and nonzero-minimally tight.
-/
theorem witness_nonvacuous_zmod_four :
    Nontrivial (ZMod 4) ∧
      ¬ IsSemisimpleRing (ZMod 4) ∧
      IsArtinianRing (ZMod 4) ∧
      IsNoetherianRing (ZMod 4) ∧
      Ring.IsLeftCEPRing (ZMod 4) ∧
      IsLeftQfd (ZMod 4) ∧
      Module.IsUniform (ZMod 4) (ZMod 4) ∧
      Module.Injective (ZMod 4) (ZMod 4) ∧
      IsWeaklyInjective (ZMod 4) (ZMod 4) ∧
      IsTight (ZMod 4) (ZMod 4) ∧
      IsEssentiallyTight (ZMod 4) (ZMod 4) ∧
      IsQuasiTight (ZMod 4) (ZMod 4) ∧
      IsNonzeroMinimallyTight (ZMod 4) (ZMod 4) := by
  have _ : Module.Injective (ZMod 4) (ZMod 4) := injective_of_zmod_four_equiv (RingEquiv.refl _)
  have hUnif : Module.IsUniform (ZMod 4) (ZMod 4) :=
    isUniform_self_of_zmod_four_equiv (RingEquiv.refl _)
  have hWeak : IsWeaklyInjective (ZMod 4) (ZMod 4) := isWeaklyInjective_of_injective
  have hNonzeroMin : IsNonzeroMinimallyTight (ZMod 4) (ZMod 4) := by
    rw [isNonzeroMinimallyTight_def]
    intro N _ _ _
    rw [isRelNonzeroMinimallyTight_def]
    intro E _ _ ε hε K hK ⟨f, hf⟩
    have hRel := hWeak.isTight.rel (N := N)
    rw [isRelTight_def] at hRel
    obtain ⟨g, hg⟩ := hRel hε K ⟨f, hf⟩
    refine ⟨g, .mk hg (hUnif.isEssential_of_ne_bot fun hbot ↦ hK ?_)⟩
    rw [eq_top_iff]; intro n _
    have hn : g (K.mkQ n) ∈ LinearMap.range g := ⟨K.mkQ n, rfl⟩
    rw [hbot, Submodule.mem_bot] at hn
    exact (Submodule.Quotient.mk_eq_zero K).mp (hg (by simpa using hn))
  have hnotSemisimple : ¬ IsSemisimpleRing (ZMod 4) := by
    intro hss
    let J : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    obtain ⟨K, hJK⟩ := (ComplementedLattice.exists_isCompl J : ∃ K, IsCompl J K)
    have hKbot : K = ⊥ := by
      by_contra hKne
      exact (Module.isUniform_iff_inf_ne_bot.mp hUnif).2
        (by
          intro hJbot
          have h2 : (2 : ZMod 4) ∈ J := Ideal.mem_span_singleton_self 2
          rw [hJbot, Submodule.mem_bot] at h2
          revert h2; decide)
        hKne hJK.disjoint.eq_bot
    have hJtop : J = ⊤ := by simpa [hKbot] using hJK.sup_eq_top
    have h1 : (1 : ZMod 4) ∈ J := hJtop ▸ trivial
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
    rcases zmod_four_equiv_cases (RingEquiv.refl (ZMod 4)) r with rfl | rfl | rfl | rfl <;>
      revert hr <;> decide
  exact ⟨⟨⟨0, 1, by decide⟩⟩, hnotSemisimple, inferInstance, inferInstance,
    Ring.isLeftCEPRing_zmod_four, isLeftQfd_of_finite (ZMod 4), hUnif, inferInstance,
    hWeak, hWeak.isTight, hWeak.isEssentiallyTight, hWeak.isQuasiTight, hNonzeroMin⟩

/-- Non-vacuity witness (right-module form over `(ZMod 4)ᵐᵒᵖ`). -/
theorem witness_nonvacuous_zmod_four_right :
    Nontrivial (ZMod 4)ᵐᵒᵖ ∧
      IsArtinianRing (ZMod 4)ᵐᵒᵖ ∧
      IsNoetherianRing (ZMod 4)ᵐᵒᵖ ∧
      Ring.IsRightCEPRing (ZMod 4) ∧
      IsRightQfd (ZMod 4) ∧
      Module.IsUniform (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      Module.Injective (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      IsWeaklyInjective (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      IsTight (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      IsEssentiallyTight (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      IsQuasiTight (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      IsNonzeroMinimallyTight (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ := by
  have _ : Finite (ZMod 4)ᵐᵒᵖ := Finite.of_equiv (ZMod 4) MulOpposite.opEquiv
  have _ : Module.Injective (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ :=
    injective_of_zmod_four_equiv zmodFourOpRingEquiv
  have hUnif : Module.IsUniform (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ :=
    isUniform_self_of_zmod_four_equiv zmodFourOpRingEquiv
  have hWeak : IsWeaklyInjective (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ := isWeaklyInjective_of_injective
  have hNonzeroMin : IsNonzeroMinimallyTight (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ := by
    rw [isNonzeroMinimallyTight_def]
    intro N _ _ _
    rw [isRelNonzeroMinimallyTight_def]
    intro E _ _ ε hε K hK ⟨f, hf⟩
    have hRel := hWeak.isTight.rel (N := N)
    rw [isRelTight_def] at hRel
    obtain ⟨g, hg⟩ := hRel hε K ⟨f, hf⟩
    refine ⟨g, .mk hg (hUnif.isEssential_of_ne_bot fun hbot ↦ hK ?_)⟩
    rw [eq_top_iff]; intro n _
    have hn : g (K.mkQ n) ∈ LinearMap.range g := ⟨K.mkQ n, rfl⟩
    rw [hbot, Submodule.mem_bot] at hn
    exact (Submodule.Quotient.mk_eq_zero K).mp (hg (by simpa using hn))
  exact ⟨⟨⟨0, 1, fun h ↦ (by decide : (0 : ZMod 4) ≠ 1) (MulOpposite.op_injective h)⟩⟩,
    zmodFourOpRingEquiv.isArtinianRing, isNoetherianRing_of_finite (ZMod 4)ᵐᵒᵖ,
    (Ring.isRightCEPRing_iff_isLeftCEPRing_mulOpposite (ZMod 4)).mpr
      (zmodFourOpRingEquiv.isLeftCEPRing_iff.mp Ring.isLeftCEPRing_zmod_four),
    (isRightQfd_iff_isLeftQfd_mulOpposite (ZMod 4)).mpr (isLeftQfd_of_finite (ZMod 4)ᵐᵒᵖ),
    hUnif, inferInstance, hWeak, hWeak.isTight, hWeak.isEssentiallyTight, hWeak.isQuasiTight,
    hNonzeroMin⟩

end Papers.arxiv_2411_12410

end
