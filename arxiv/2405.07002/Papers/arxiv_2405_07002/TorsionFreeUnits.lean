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

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Papers.arxiv_2405_07002.ExponentLattice
public import Papers.arxiv_2405_07002.IntegralOrders
public import Papers.arxiv_2405_07002.OrderDecomp
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.GroupTheory.Finiteness

/-!
# Torsion-Free Reduced Polynomial Quotients (`arXiv:2405.07002`, Section 4)

Formalizes the minimal-prime / primitive-idempotent dictionary (`\label{lemma:torsion_free}`) and
full multi-step correctness of Corollary `\label{alg:unit_group_torsion_free}` for reduced
torsion-free finite $\mathbb{Z}$-algebras from Section 4 of Martin Kreuzer and Florian Walsh,
*Computing the unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`).

## Main declarations

* `Papers.«arxiv-2405.07002».ideal_eq_iInf_minimalPrimes_of_isReduced`,
  `Papers.«arxiv-2405.07002».torsion_free_rat_quotient_props`,
  `Papers.«arxiv-2405.07002».torsion_free_rat_maximal_ideals`,
  `Papers.«arxiv-2405.07002».torsion_free_exists_idempotent_lifts`,
  `Papers.«arxiv-2405.07002».torsion_free_idempotents_complete_primitive`,
  `Papers.«arxiv-2405.07002».torsion_free_cornerOrder_equiv`,
  `Papers.«arxiv-2405.07002».torsion_free_cornerIdeal_eq`,
  `Papers.«arxiv-2405.07002».torsion_free_complement_cornerIdeal_eq`,
  `Papers.«arxiv-2405.07002».torsion_free_subset_minimalPrimes`: rational maximal ideals,
  primitive idempotents, corner orders, and corner ideals (`\label{lemma:torsion_free}`).
* `Papers.«arxiv-2405.07002».torsion_free_gluing_step_correct`,
  `Papers.«arxiv-2405.07002».torsion_free_unit_group_algorithm_correct`: polynomial-quotient
  gluing step and full multi-step iterative correctness of Corollary
  `\label{alg:unit_group_torsion_free}`.

## Source correspondence

* `unit_group_paper.tex`, Section 4 (`arXiv:2405.07002`):
  * Lemma (`\label{lemma:torsion_free}`, lines 735–765):
    `ideal_eq_iInf_minimalPrimes_of_isReduced`, `torsion_free_rat_quotient_props`,
    `torsion_free_rat_maximal_ideals`, `torsion_free_exists_idempotent_lifts`,
    `torsion_free_idempotents_complete_primitive`, `torsion_free_cornerOrder_equiv`,
    `torsion_free_cornerIdeal_eq`, `torsion_free_complement_cornerIdeal_eq`,
    `torsion_free_subset_minimalPrimes`.
  * Corollary (`\label{alg:unit_group_torsion_free}`, lines 770–811):
    `torsion_free_gluing_step_correct`, `torsion_free_unit_group_algorithm_correct`.

## Formalization notes

* In `\label{lemma:torsion_free}`(c) (line 748), the index inside the intersection is printed as
  $\bigcap_{j \neq i} \mathfrak{p}_i / I$ for $\bigcap_{j \neq i} \mathfrak{p}_j / I$ (the
  proof on line 762 uses $\mathfrak{p}_j / I$).
-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped TensorProduct

/-! ### Part 4: Lemma `\label{lemma:torsion_free}` -/

section TorsionFreePolyQuotient

private lemma exists_rat_poly_clear_den' {n : ℕ} (q : MvPolynomial (Fin n) ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ p : MvPolynomial (Fin n) ℤ, C (d : ℚ) * q = ratMap n p := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(r.den : ℤ), Int.ofNat_ne_zero.mpr r.den_nz, C r.num, ?_⟩
    rw [ratMap_C, ← map_mul]
    congr 1
    rw [Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  | add q₁ q₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, p₁, hp₁⟩
    rcases ih₂ with ⟨d₂, hd₂, p₂, hp₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, C d₂ * p₁ + C d₁ * p₂, ?_⟩
    rw [map_add, map_mul, map_mul, ratMap_C, ratMap_C, ← hp₁, ← hp₂, Int.cast_mul, map_mul]
    ring
  | mul_X q i ih =>
    rcases ih with ⟨d, hd, p, hp⟩
    exact ⟨d, hd, p * X i, by rw [map_mul, ratMap_X, ← hp, mul_assoc]⟩

/-- For a reduced quotient `ℤ[x₁,…,xₙ] ⧸ I` with minimal primes enumerated by `p : Fin m → Ideal`,
we have `I = ⨅ i, p i`. -/
theorem ideal_eq_iInf_minimalPrimes_of_isReduced {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_range : Set.range p = I.minimalPrimes) :
    I = ⨅ i : Fin m, p i := by
  have hrad : I.radical = I := by
    refine le_antisymm ?_ Ideal.le_radical
    intro f ⟨k, hfk⟩
    have hq : (Ideal.Quotient.mk I f) ^ k = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hfk
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ ⟨k, hq⟩)
  rw [← hrad, ← Ideal.sInf_minimalPrimes, ← hp_range, sInf_range]

private lemma ratMap_comap_map_eq_self_of_torsionFree {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] :
    Ideal.comap (ratMap n) (I.map (ratMap n)) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro f hf
  rcases (ideal_rat_extension_comap_eq_torsion I f).mp hf with ⟨d, hd, hdf⟩
  have hsmul : d • Ideal.Quotient.mk I f = 0 := by
    have h1 : Ideal.Quotient.mk I (C d * f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdf
    rw [map_mul] at h1
    have hC : Ideal.Quotient.mk I (C d) = (d : MvPolynomial (Fin n) ℤ ⧸ I) := by
      rw [← map_intCast (Ideal.Quotient.mk I)]; rfl
    rwa [hC, ← zsmul_eq_mul] at h1
  have h0 : Ideal.Quotient.mk I f = 0 := (smul_eq_zero.mp hsmul).resolve_left hd
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

private lemma minimalPrime_comap_C_eq_bot_of_torsionFree {n : ℕ}
    {I q : Ideal (MvPolynomial (Fin n) ℤ)}
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (hq : q ∈ I.minimalPrimes) :
    q.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥ := by
  refine eq_bot_iff.mpr fun d hd ↦ ?_
  by_contra hd0
  obtain ⟨y, hyI, hdy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hq hd
  have hsmul : d • Ideal.Quotient.mk I y = 0 := by
    have h1 : Ideal.Quotient.mk I (C d * y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdy
    rw [map_mul] at h1
    have hC : Ideal.Quotient.mk I (C d) = (d : MvPolynomial (Fin n) ℤ ⧸ I) := by
      rw [← map_intCast (Ideal.Quotient.mk I)]; rfl
    rwa [hC, ← zsmul_eq_mul] at h1
  have hy0 : Ideal.Quotient.mk I y = 0 := (smul_eq_zero.mp hsmul).resolve_left hd0
  exact hyI (Ideal.Quotient.eq_zero_iff_mem.mp hy0)

private lemma ratMap_comap_map_prime_eq_self {n : ℕ}
    {q : Ideal (MvPolynomial (Fin n) ℤ)} [q.IsPrime]
    (hqC : q.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥) :
    Ideal.comap (ratMap n) (q.map (ratMap n)) = q := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro f hf
  rcases (ideal_rat_extension_comap_eq_torsion q f).mp hf with ⟨d, hd, hdf⟩
  have hd_notMem : C d ∉ q := by
    intro hmem
    have : d ∈ q.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) := hmem
    rw [hqC, Ideal.mem_bot] at this
    exact hd this
  exact (Ideal.IsPrime.mem_or_mem inferInstance hdf).resolve_left hd_notMem

private lemma ratMap_map_isPrime {n : ℕ}
    {q : Ideal (MvPolynomial (Fin n) ℤ)} [q.IsPrime]
    (hqC : q.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥) :
    (q.map (ratMap n)).IsPrime := by
  have hcomap := ratMap_comap_map_prime_eq_self hqC
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) ℤ) ∈ q := by
      rw [← hcomap, Ideal.mem_comap, htop]
      exact Submodule.mem_top
    exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one)
  · intro g₁ g₂ hmul
    obtain ⟨d₁, hd₁, f₁, hf₁⟩ := exists_rat_poly_clear_den' g₁
    obtain ⟨d₂, hd₂, f₂, hf₂⟩ := exists_rat_poly_clear_den' g₂
    have hprod : ratMap n (f₁ * f₂) ∈ q.map (ratMap n) := by
      rw [map_mul, ← hf₁, ← hf₂]
      have : C (d₁ : ℚ) * g₁ * (C (d₂ : ℚ) * g₂) = (C (d₁ : ℚ) * C (d₂ : ℚ)) * (g₁ * g₂) := by
        ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hmul
    have hf12 : f₁ * f₂ ∈ q := by rwa [← hcomap, Ideal.mem_comap]
    rcases Ideal.IsPrime.mem_or_mem inferInstance hf12 with h1 | h2
    · left
      have : g₁ = C ((d₁ : ℚ)⁻¹) * ratMap n f₁ := by
        rw [← hf₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd₁),
          map_one, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h1)
    · right
      have : g₂ = C ((d₂ : ℚ)⁻¹) * ratMap n f₂ := by
        rw [← hf₂, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd₂),
          map_one, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h2)

/-- Basic structural properties of the rational base change `A = ℚ[x₁,…,xₙ] ⧸ Iℚ[x₁,…,xₙ]` and the
embedded order `𝒪_R ⊆ A` for a reduced torsion-free finite `ℤ`-algebra `ℤ[x₁,…,xₙ] ⧸ I`
(`\label{lemma:torsion_free}`). -/
theorem torsion_free_rat_quotient_props {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] :
    let I_Q := I.map (ratMap n)
    let A := MvPolynomial (Fin n) ℚ ⧸ I_Q
    let ι : (MvPolynomial (Fin n) ℤ ⧸ I) →+* A :=
      Ideal.quotientMap I_Q (ratMap n) Ideal.le_comap_map
    IsReduced A ∧ Module.Finite ℚ A ∧ IsArtinianRing A ∧ Function.Injective ι ∧
      TauCeti.IntegralOrder.IsOrder ℚ ι.toIntAlgHom.range ∧
      Nonempty (ι.toIntAlgHom.range ≃+* (MvPolynomial (Fin n) ℤ ⧸ I)) := by
  intro I_Q A ι
  obtain ⟨_, _, hRedQ, _, _⟩ :=
    rat_baseChange_reduced_artinian_and_order (MvPolynomial (Fin n) ℤ ⧸ I)
  have hIQ_eq : I.map (MvPolynomial.map (Int.castRingHom ℚ)) = I_Q := by
    rw [← ratMap_def n]
  let e : (ℚ ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) ≃+* A :=
    (baseChangeQuotientEquiv ℚ I).trans (Ideal.quotEquivOfEq hIQ_eq)
  have he_smul (q : ℚ) (z : ℚ ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) : e (q • z) = q • e z := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.den : ℕ) • (q • z) = q.num • z := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm, Rat.mul_den_eq_num,
        Int.cast_smul_eq_zsmul]
    have h2 : (q.den : ℕ) • e (q • z) = (q.den : ℕ) • (q • e z) := by
      rw [← map_nsmul, h1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, ← Rat.mul_den_eq_num,
        mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul]
    have h3 : (q.den : ℚ) • e (q • z) = (q.den : ℚ) • (q • e z) := by
      simpa only [Nat.cast_smul_eq_nsmul] using h2
    have h4 := congrArg (fun w : A ↦ (q.den : ℚ)⁻¹ • w) h3
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hd, one_smul, one_smul] at h4
    exact h4
  let eLin : (ℚ ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) ≃ₗ[ℚ] A :=
    { e.toAddEquiv with map_smul' := he_smul }
  have : Module.Finite ℚ A := Module.Finite.equiv eLin
  have hArtA : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  have hRedA : IsReduced A := by
    refine ⟨fun x ⟨k, hxk⟩ ↦ ?_⟩
    have hy : e.symm x ^ k = 0 := by rw [← map_pow, hxk, map_zero]
    have hy0 : e.symm x = 0 := IsReduced.eq_zero _ ⟨k, hy⟩
    simpa using congrArg e hy0
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf0 : Ideal.Quotient.mk I_Q (ratMap n f) = 0 := by
      have hmk : ι (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I_Q (ratMap n f) :=
        Ideal.quotientMap_mk (H := Ideal.le_comap_map)
      exact hmk.symm.trans hx
    have hf : ratMap n f ∈ I_Q := Ideal.Quotient.eq_zero_iff_mem.mp hf0
    have hfI : f ∈ I := by
      rw [← ratMap_comap_map_eq_self_of_torsionFree I]
      exact hf
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfI
  have hOrder : TauCeti.IntegralOrder.IsOrder ℚ ι.toIntAlgHom.range := by
    rw [TauCeti.IntegralOrder.isOrder_iff]
    refine ⟨Module.Finite.of_surjective ι.toIntAlgHom.rangeRestrict.toLinearMap
      (AlgHom.rangeRestrict_surjective _), ?_⟩
    refine eq_top_iff.mpr fun a _ ↦ ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨d, hd, f, hf⟩ := exists_rat_poly_clear_den' q
    have hq_eq : Ideal.Quotient.mk I_Q q =
        ((d : ℚ)⁻¹) • Ideal.Quotient.mk I_Q (ratMap n f) := by
      have h1 := congrArg (Ideal.Quotient.mk I_Q) hf
      rw [map_mul] at h1
      have h2 : Ideal.Quotient.mk I_Q (C (d : ℚ)) = algebraMap ℚ A (d : ℚ) := rfl
      rw [h2, ← Algebra.smul_def] at h1
      have h3 := congrArg (fun z : A ↦ ((d : ℚ)⁻¹) • z) h1
      rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), one_smul] at h3
      exact h3
    rw [hq_eq]
    exact Submodule.smul_mem _ ((d : ℚ)⁻¹) (Submodule.subset_span ⟨Ideal.Quotient.mk I f, rfl⟩)
  exact ⟨hRedA, inferInstance, hArtA, hι_inj, hOrder,
    ⟨(AlgEquiv.ofInjective ι.toIntAlgHom hι_inj).symm.toRingEquiv⟩⟩

/-- Lemma `\label{lemma:torsion_free}`(a) (maximal ideals): for a reduced torsion-free finite
`ℤ`-algebra `ℤ[x₁,…,xₙ] ⧸ I` with minimal primes `p : Fin m → Ideal`, the extended ideals
`m_i = (p i).map (ratMap n)` are distinct, maximal, pairwise coprime, and exhaust all maximal
ideals of `ℚ[x₁,…,xₙ]` containing `I.map (ratMap n)`. -/
theorem torsion_free_rat_maximal_ideals {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes) :
    (∀ i, ((p i).map (ratMap n)).IsMaximal) ∧
    Function.Injective (fun i ↦ (p i).map (ratMap n)) ∧
    Pairwise (Function.onFun IsCoprime (fun i ↦ (p i).map (ratMap n))) ∧
    {J : Ideal (MvPolynomial (Fin n) ℚ) | I.map (ratMap n) ≤ J ∧ J.IsMaximal} =
      Set.range (fun i ↦ (p i).map (ratMap n)) := by
  obtain ⟨_, _, hArtA, _, _, _⟩ := torsion_free_rat_quotient_props I
  have hp_min : ∀ i, p i ∈ I.minimalPrimes := fun i ↦ hp_range ▸ ⟨i, rfl⟩
  have hp_prime : ∀ i, (p i).IsPrime := fun i ↦ (hp_min i).isPrime
  have hp_C : ∀ i, (p i).comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥ :=
    fun i ↦ minimalPrime_comap_C_eq_bot_of_torsionFree (hp_min i)
  have hm_prime : ∀ i, ((p i).map (ratMap n)).IsPrime := fun i ↦ by
    have : (p i).IsPrime := hp_prime i
    exact ratMap_map_isPrime (hp_C i)
  have hm_comap : ∀ i, Ideal.comap (ratMap n) ((p i).map (ratMap n)) = p i := fun i ↦ by
    have : (p i).IsPrime := hp_prime i
    exact ratMap_comap_map_prime_eq_self (hp_C i)
  have hm_max : ∀ i, ((p i).map (ratMap n)).IsMaximal := fun i ↦ by
    have hle : I.map (ratMap n) ≤ (p i).map (ratMap n) := Ideal.map_mono (hp_min i).le
    have : ((p i).map (ratMap n)).IsPrime := hm_prime i
    have : (((p i).map (ratMap n)).map (Ideal.Quotient.mk (I.map (ratMap n)))).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hle
    have : IsArtinianRing (MvPolynomial (Fin n) ℚ ⧸ I.map (ratMap n)) := hArtA
    have : (((p i).map (ratMap n)).map (Ideal.Quotient.mk (I.map (ratMap n)))).IsMaximal :=
      (IsArtinianRing.isPrime_iff_isMaximal _).mp inferInstance
    have hcomap_eq :
        (((p i).map (ratMap n)).map (Ideal.Quotient.mk (I.map (ratMap n)))).comap
          (Ideal.Quotient.mk (I.map (ratMap n))) = (p i).map (ratMap n) := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle]
    rw [← hcomap_eq]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hm_inj : Function.Injective (fun i ↦ (p i).map (ratMap n)) := fun i j h ↦ by
    apply hp_inj
    rw [← hm_comap i, ← hm_comap j]
    exact congrArg (Ideal.comap (ratMap n)) h
  have hm_coprime : Pairwise (Function.onFun IsCoprime (fun i ↦ (p i).map (ratMap n))) := by
    intro i j hij
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne (hm_max i) (hm_max j) (fun h ↦ hij (hm_inj h))
  refine ⟨hm_max, hm_inj, hm_coprime, ?_⟩
  ext J
  constructor
  · rintro ⟨hIJ, hJmax⟩
    have : J.IsPrime := hJmax.isPrime
    have : (J.comap (ratMap n)).IsPrime := Ideal.IsPrime.comap (ratMap n)
    have hI_le_comap : I ≤ J.comap (ratMap n) :=
      Ideal.le_comap_map.trans (Ideal.comap_mono hIJ)
    obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le hI_le_comap
    rw [← hp_range] at hq_min
    rcases hq_min with ⟨i, rfl⟩
    have hm_le : (p i).map (ratMap n) ≤ J := Ideal.map_le_iff_le_comap.mpr hq_le
    exact ⟨i, (hm_max i).eq_of_le hJmax.ne_top hm_le⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Ideal.map_mono (hp_min i).le, hm_max i⟩

private lemma rat_ideal_eq_iInf_map_minimalPrimes {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_range : Set.range p = I.minimalPrimes) :
    I.map (ratMap n) = ⨅ i : Fin m, (p i).map (ratMap n) := by
  have hI_eq := ideal_eq_iInf_minimalPrimes_of_isReduced I p hp_range
  have hm_comap : ∀ i, Ideal.comap (ratMap n) ((p i).map (ratMap n)) = p i := fun i ↦ by
    have hmin : p i ∈ I.minimalPrimes := hp_range ▸ ⟨i, rfl⟩
    have : (p i).IsPrime := hmin.isPrime
    exact ratMap_comap_map_prime_eq_self (minimalPrime_comap_C_eq_bot_of_torsionFree hmin)
  refine le_antisymm (le_iInf fun i ↦ Ideal.map_mono (hI_eq ▸ iInf_le p i)) fun g hg ↦ ?_
  obtain ⟨d, hd, f, hf⟩ := exists_rat_poly_clear_den' g
  have hf_mem : ∀ i, f ∈ p i := fun i ↦ by
    rw [← hm_comap i, Ideal.mem_comap, ← hf]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_iInf.mp hg i)
  have hfI : f ∈ I := by rw [hI_eq]; exact Ideal.mem_iInf.mpr hf_mem
  have hg_eq : g = C ((d : ℚ)⁻¹) * ratMap n f := by
    rw [← hf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), map_one, one_mul]
  rw [hg_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfI)

/-- Lemma `\label{lemma:torsion_free}`(a) (existence of lifts): there exist polynomials
`q, r : Fin m → ℚ[x₁,…,xₙ]` with `q i ∈ ⨅ j ≠ i, m_j`, `r i ∈ m_i`, and `q i + r i = 1`. -/
theorem torsion_free_exists_idempotent_lifts {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes) :
    ∃ q r : Fin m → MvPolynomial (Fin n) ℚ, ∀ i : Fin m,
      q i ∈ (⨅ (j : Fin m) (_ : j ≠ i), (p j).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧
      q i + r i = 1 := by
  obtain ⟨_, _, hm_coprime, _⟩ := torsion_free_rat_maximal_ideals I p hp_inj hp_range
  let M : Fin m → Ideal (MvPolynomial (Fin n) ℚ) := fun i ↦ (p i).map (ratMap n)
  let eCRT := Ideal.quotientInfRingEquivPiQuotient M hm_coprime
  have hex : ∀ i : Fin m, ∃ qi : MvPolynomial (Fin n) ℚ,
      eCRT (Ideal.Quotient.mk (⨅ j, M j) qi) =
        Pi.single (M := fun j ↦ MvPolynomial (Fin n) ℚ ⧸ M j) i 1 := by
    intro i
    obtain ⟨x, hx⟩ := eCRT.surjective (Pi.single i 1)
    obtain ⟨qi, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨qi, hx⟩
  choose q hq using hex
  refine ⟨q, fun i ↦ 1 - q i, fun i ↦ ⟨?_, ?_, add_sub_cancel _ _⟩⟩
  · rw [Ideal.mem_iInf]
    intro j
    rw [Ideal.mem_iInf]
    intro hji
    have hval := congrArg (fun f ↦ f j) (hq i)
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, Pi.single_eq_of_ne hji] at hval
    exact Ideal.Quotient.eq_zero_iff_mem.mp hval
  · have hval := congrArg (fun f ↦ f i) (hq i)
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, Pi.single_eq_same] at hval
    exact Ideal.Quotient.eq.mp hval.symm

private noncomputable def ratQuotientCrtEquiv {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes) :
    (MvPolynomial (Fin n) ℚ ⧸ I.map (ratMap n)) ≃+*
      ∀ j : Fin m, MvPolynomial (Fin n) ℚ ⧸ (p j).map (ratMap n) :=
  (Ideal.quotEquivOfEq (rat_ideal_eq_iInf_map_minimalPrimes I p hp_range)).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun j ↦ (p j).map (ratMap n))
      (torsion_free_rat_maximal_ideals I p hp_inj hp_range).2.2.1)

private lemma ratQuotientCrtEquiv_mk {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes)
    (g : MvPolynomial (Fin n) ℚ) (j : Fin m) :
    ratQuotientCrtEquiv I p hp_inj hp_range (Ideal.Quotient.mk (I.map (ratMap n)) g) j =
      Ideal.Quotient.mk ((p j).map (ratMap n)) g := by
  simp [ratQuotientCrtEquiv, Ideal.quotEquivOfEq_mk, Ideal.quotientInfRingEquivPiQuotient_mk_apply]

private lemma ratQuotientCrtEquiv_qbar {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes)
    (q r : Fin m → MvPolynomial (Fin n) ℚ)
    (hqr : ∀ i : Fin m,
      q i ∈ (⨅ (j : Fin m) (_ : j ≠ i), (p j).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧ q i + r i = 1) (i : Fin m) :
    ratQuotientCrtEquiv I p hp_inj hp_range (Ideal.Quotient.mk (I.map (ratMap n)) (q i)) =
      Pi.single (M := fun j ↦ MvPolynomial (Fin n) ℚ ⧸ (p j).map (ratMap n)) i 1 := by
  ext j
  rw [ratQuotientCrtEquiv_mk]
  by_cases hji : j = i
  · subst hji
    rw [Pi.single_eq_same]
    have hsub : r j = 1 - q j := eq_sub_of_add_eq' (hqr j).2.2
    exact (Ideal.Quotient.eq.mpr (hsub ▸ (hqr j).2.1)).symm
  · rw [Pi.single_eq_of_ne hji]
    have hmem : q i ∈ (p j).map (ratMap n) :=
      Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (hqr i).1 j) hji
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

/-- Lemma `\label{lemma:torsion_free}`(a) (primitive orthogonal idempotents): for any lifts `q, r`
with `q i ∈ ⨅ j ≠ i, m_j`, `r i ∈ m_i`, `q i + r i = 1`, the residue classes `qbar i` form a
complete family of primitive orthogonal idempotents in `ℚ[x₁,…,xₙ] ⧸ Iℚ[x₁,…,xₙ]`. -/
theorem torsion_free_idempotents_complete_primitive {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes)
    (q r : Fin m → MvPolynomial (Fin n) ℚ)
    (hqr : ∀ i : Fin m,
      q i ∈ (⨅ (j : Fin m) (_ : j ≠ i), (p j).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧ q i + r i = 1) :
    CompleteOrthogonalIdempotents (fun i ↦ Ideal.Quotient.mk (I.map (ratMap n)) (q i)) ∧
    ∀ i : Fin m, TauCeti.IsPrimitiveIdempotent (Ideal.Quotient.mk (I.map (ratMap n)) (q i)) := by
  let eCRT := ratQuotientCrtEquiv I p hp_inj hp_range
  have hcomp : eCRT.toRingHom ∘ (fun i ↦ Ideal.Quotient.mk (I.map (ratMap n)) (q i)) =
      fun i ↦ Pi.single (M := fun j ↦ MvPolynomial (Fin n) ℚ ⧸ (p j).map (ratMap n)) i 1 :=
    funext fun i ↦ ratQuotientCrtEquiv_qbar I p hp_inj hp_range q r hqr i
  have hcomplete : CompleteOrthogonalIdempotents
      (fun i ↦ Ideal.Quotient.mk (I.map (ratMap n)) (q i)) := by
    rw [← CompleteOrthogonalIdempotents.map_injective_iff eCRT.toRingHom eCRT.injective, hcomp]
    exact CompleteOrthogonalIdempotents.single _
  have hm_max := (torsion_free_rat_maximal_ideals I p hp_inj hp_range).1
  refine ⟨hcomplete, fun i ↦ ?_⟩
  apply TauCeti.IsPrimitiveIdempotent.of_map eCRT.toRingHom eCRT.injective
  have heq : eCRT.toRingHom (Ideal.Quotient.mk (I.map (ratMap n)) (q i)) =
      Pi.single (M := fun j ↦ MvPolynomial (Fin n) ℚ ⧸ (p j).map (ratMap n)) i 1 :=
    congrFun hcomp i
  rw [heq]
  have : ((p i).map (ratMap n)).IsMaximal := hm_max i
  have : IsDomain (MvPolynomial (Fin n) ℚ ⧸ (p i).map (ratMap n)) := Ideal.Quotient.isDomain _
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq
    ((CompleteOrthogonalIdempotents.single _).idem i) ?_ ?_
  · intro h0
    have hval := congrFun h0 i
    simp only [Pi.single_eq_same, Pi.zero_apply] at hval
    exact one_ne_zero hval
  · intro f hf hmul _
    have hcoord_ne : ∀ j, j ≠ i → f j = 0 := fun j hji ↦ by
      have hv := congrFun hmul j
      simp only [Pi.mul_apply, Pi.single_eq_of_ne hji, zero_mul] at hv
      exact hv.symm
    have hi_idem : f i * f i = f i := congrFun hf.eq i
    have hi_cases : f i = 0 ∨ f i = 1 := by
      have : f i * (f i - 1) = 0 := by rw [mul_sub, mul_one, hi_idem, sub_self]
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hi_cases with h0 | h1
    · left
      ext j
      by_cases hji : j = i
      · subst hji; exact h0
      · exact hcoord_ne j hji
    · right
      ext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · simp [hji, hcoord_ne j hji]

/-- Lemma `\label{lemma:torsion_free}`(b): for each primitive idempotent `qbar i`, the corner
order `cornerOrder (hqbar_idem i) 𝒪_R` is isomorphic as a ring to `ℤ[x₁,…,xₙ] ⧸ p i`. -/
theorem torsion_free_cornerOrder_equiv {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes)
    (q r : Fin m → MvPolynomial (Fin n) ℚ)
    (hqr : ∀ i : Fin m,
      q i ∈ (⨅ (j : Fin m) (_ : j ≠ i), (p j).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧ q i + r i = 1)
    (i : Fin m) :
    let I_Q := I.map (ratMap n)
    let ι : (MvPolynomial (Fin n) ℤ ⧸ I) →+* (MvPolynomial (Fin n) ℚ ⧸ I_Q) :=
      Ideal.quotientMap I_Q (ratMap n) Ideal.le_comap_map
    let hqbar :=
      (torsion_free_idempotents_complete_primitive I p hp_inj hp_range q r hqr).1.idem i
    Nonempty (cornerOrder hqbar ι.toIntAlgHom.range ≃+* (MvPolynomial (Fin n) ℤ ⧸ p i)) := by
  intro I_Q ι hqbar
  let 𝒪_R : Subalgebra ℤ (MvPolynomial (Fin n) ℚ ⧸ I_Q) := ι.toIntAlgHom.range
  let ψ : MvPolynomial (Fin n) ℤ →+* cornerOrder hqbar 𝒪_R :=
    (cornerOrderProj hqbar 𝒪_R).comp
      (ι.toIntAlgHom.rangeRestrict.toRingHom.comp (Ideal.Quotient.mk I))
  have hψ_surj : Function.Surjective ψ :=
    (cornerOrderProj_surjective hqbar 𝒪_R).comp
      ((AlgHom.rangeRestrict_surjective ι.toIntAlgHom).comp Ideal.Quotient.mk_surjective)
  let eCRT := ratQuotientCrtEquiv I p hp_inj hp_range
  have hp_min : p i ∈ I.minimalPrimes := hp_range ▸ ⟨i, rfl⟩
  have : (p i).IsPrime := hp_min.isPrime
  have hm_comap : Ideal.comap (ratMap n) ((p i).map (ratMap n)) = p i :=
    ratMap_comap_map_prime_eq_self (minimalPrime_comap_C_eq_bot_of_torsionFree hp_min)
  have hker : RingHom.ker ψ = p i := by
    ext f
    rw [RingHom.mem_ker]
    have hψf : (ψ f).1.1 = Ideal.Quotient.mk I_Q (q i) * Ideal.Quotient.mk I_Q (ratMap n f) := by
      change ((cornerOrderProj hqbar 𝒪_R _ : cornerOrder hqbar 𝒪_R).1).1 = _
      rw [coe_cornerOrderProj]
      rfl
    have hval : (ψ f = 0) ↔
        Ideal.Quotient.mk I_Q (q i) * Ideal.Quotient.mk I_Q (ratMap n f) = 0 := by
      constructor
      · intro h0
        rw [← hψf, h0]; rfl
      · intro h0
        apply Subtype.ext; apply Subtype.ext
        rw [hψf, h0]; rfl
    rw [hval]
    have hcrt : Ideal.Quotient.mk I_Q (q i) * Ideal.Quotient.mk I_Q (ratMap n f) = 0 ↔
        eCRT (Ideal.Quotient.mk I_Q (q i) * Ideal.Quotient.mk I_Q (ratMap n f)) = 0 :=
      ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eCRT.injective (by rwa [map_zero])⟩
    rw [hcrt, map_mul, ratQuotientCrtEquiv_qbar I p hp_inj hp_range q r hqr i, funext_iff]
    constructor
    · intro h
      have hi := h i
      rw [Pi.mul_apply, Pi.single_eq_same, one_mul, ratQuotientCrtEquiv_mk, Pi.zero_apply] at hi
      rw [← hm_comap, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hi
    · intro hf j
      rw [Pi.mul_apply, Pi.zero_apply, ratQuotientCrtEquiv_mk]
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same, one_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hf
      · rw [Pi.single_eq_of_ne hji, zero_mul]
  exact ⟨((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hψ_surj)).symm⟩

/-- Lemma `\label{lemma:torsion_free}`(c): the preimage of `cornerIdeal (hqbar_idem i) 𝒪_R` in
`ℤ[x₁,…,xₙ] ⧸ I` equals `⨅ j ≠ i, (p j).map (Ideal.Quotient.mk I)`, and its contraction to
`ℤ[x₁,…,xₙ]` equals `⨅ j ≠ i, p j`. -/
theorem torsion_free_cornerIdeal_eq {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes)
    (q r : Fin m → MvPolynomial (Fin n) ℚ)
    (hqr : ∀ i : Fin m,
      q i ∈ (⨅ (j : Fin m) (_ : j ≠ i), (p j).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧ q i + r i = 1)
    (i : Fin m) :
    let I_Q := I.map (ratMap n)
    let ι : (MvPolynomial (Fin n) ℤ ⧸ I) →+* (MvPolynomial (Fin n) ℚ ⧸ I_Q) :=
      Ideal.quotientMap I_Q (ratMap n) Ideal.le_comap_map
    let hqbar :=
      (torsion_free_idempotents_complete_primitive I p hp_inj hp_range q r hqr).1.idem i
    let J := (cornerIdeal hqbar ι.toIntAlgHom.range).comap ι.toIntAlgHom.rangeRestrict.toRingHom
    J = ⨅ (j : Fin m) (_ : j ≠ i), (p j).map (Ideal.Quotient.mk I) ∧
    J.comap (Ideal.Quotient.mk I) = ⨅ (j : Fin m) (_ : j ≠ i), p j := by
  intro I_Q ι hqbar J
  let eCRT := ratQuotientCrtEquiv I p hp_inj hp_range
  have hm_comap : ∀ j, Ideal.comap (ratMap n) ((p j).map (ratMap n)) = p j := fun j ↦ by
    have hmin : p j ∈ I.minimalPrimes := hp_range ▸ ⟨j, rfl⟩
    have : (p j).IsPrime := hmin.isPrime
    exact ratMap_comap_map_prime_eq_self (minimalPrime_comap_C_eq_bot_of_torsionFree hmin)
  have hmem_mk : ∀ f : MvPolynomial (Fin n) ℤ,
      Ideal.Quotient.mk I f ∈ J ↔ ∀ j : Fin m, j ≠ i → f ∈ p j := by
    intro f
    have hι_mk : ((ι.toIntAlgHom.rangeRestrict.toRingHom (Ideal.Quotient.mk I f) :
        ι.toIntAlgHom.range) : MvPolynomial (Fin n) ℚ ⧸ I_Q) =
        Ideal.Quotient.mk I_Q (ratMap n f) := Ideal.quotientMap_mk (H := Ideal.le_comap_map)
    rw [Ideal.mem_comap, mem_cornerIdeal_iff, hι_mk]
    have hcrt : Ideal.Quotient.mk I_Q (q i) * Ideal.Quotient.mk I_Q (ratMap n f) =
          Ideal.Quotient.mk I_Q (ratMap n f) ↔
        eCRT (Ideal.Quotient.mk I_Q (q i) * Ideal.Quotient.mk I_Q (ratMap n f)) =
          eCRT (Ideal.Quotient.mk I_Q (ratMap n f)) :=
      ⟨fun h ↦ congrArg eCRT h, fun h ↦ eCRT.injective h⟩
    rw [hcrt, map_mul, ratQuotientCrtEquiv_qbar I p hp_inj hp_range q r hqr i, funext_iff]
    constructor
    · intro h j hji
      have hj := h j
      rw [Pi.mul_apply, Pi.single_eq_of_ne hji, zero_mul, ratQuotientCrtEquiv_mk] at hj
      rw [← hm_comap j, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hj.symm
    · intro h j
      rw [Pi.mul_apply, ratQuotientCrtEquiv_mk]
      by_cases hji : j = i
      · subst hji; rw [Pi.single_eq_same, one_mul]
      · rw [Pi.single_eq_of_ne hji, zero_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (h j hji))).symm
  have hcomap_eq : J.comap (Ideal.Quotient.mk I) = ⨅ (j : Fin m) (_ : j ≠ i), p j := by
    ext f
    simp only [Ideal.mem_comap, Ideal.mem_iInf, hmem_mk]
  have hJ_eq : J = ⨅ (j : Fin m) (_ : j ≠ i), (p j).map (Ideal.Quotient.mk I) := by
    ext x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hmem_mk, Ideal.mem_iInf]
    refine ⟨fun h j ↦ Ideal.mem_iInf.mpr fun hji ↦ Ideal.mem_map_of_mem _ (h j hji),
      fun h j hji ↦ ?_⟩
    have hj := Ideal.mem_iInf.mp (h j) hji
    have hle : I ≤ p j := (hp_range ▸ ⟨j, rfl⟩ : p j ∈ I.minimalPrimes).le
    have hcm : ((p j).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p j := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle]
    rw [← hcm, Ideal.mem_comap]
    exact hj
  exact ⟨hJ_eq, hcomap_eq⟩

/-- Lemma `\label{lemma:torsion_free}`(d): for `f = ∑ i ≠ j, qbar i`, the preimage of
`cornerIdeal hf_idem 𝒪_R` in `ℤ[x₁,…,xₙ] ⧸ I` equals `(p j).map (Ideal.Quotient.mk I)`, and its
contraction to `ℤ[x₁,…,xₙ]` equals `p j`. -/
theorem torsion_free_complement_cornerIdeal_eq {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes)
    (q r : Fin m → MvPolynomial (Fin n) ℚ)
    (hqr : ∀ i : Fin m,
      q i ∈ (⨅ (j : Fin m) (_ : j ≠ i), (p j).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧ q i + r i = 1)
    (j : Fin m) :
    let I_Q := I.map (ratMap n)
    let ι : (MvPolynomial (Fin n) ℤ ⧸ I) →+* (MvPolynomial (Fin n) ℚ ⧸ I_Q) :=
      Ideal.quotientMap I_Q (ratMap n) Ideal.le_comap_map
    let hf := (torsion_free_idempotents_complete_primitive I p hp_inj hp_range q r
      hqr).1.toOrthogonalIdempotents.isIdempotentElem_sum (s := Finset.univ.erase j)
    let J := (cornerIdeal hf ι.toIntAlgHom.range).comap ι.toIntAlgHom.rangeRestrict.toRingHom
    J = (p j).map (Ideal.Quotient.mk I) ∧ J.comap (Ideal.Quotient.mk I) = p j := by
  intro I_Q ι hf J
  let eCRT := ratQuotientCrtEquiv I p hp_inj hp_range
  have hp_min : p j ∈ I.minimalPrimes := hp_range ▸ ⟨j, rfl⟩
  have : (p j).IsPrime := hp_min.isPrime
  have hm_comap : Ideal.comap (ratMap n) ((p j).map (ratMap n)) = p j :=
    ratMap_comap_map_prime_eq_self (minimalPrime_comap_C_eq_bot_of_torsionFree hp_min)
  have hf_crt : ∀ k : Fin m,
      eCRT (∑ i ∈ Finset.univ.erase j, Ideal.Quotient.mk I_Q (q i)) k =
        if k = j then 0 else 1 := by
    intro k
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i ∈ Finset.univ.erase j,
        eCRT (Ideal.Quotient.mk I_Q (q i)) k =
          Pi.single (M := fun t ↦ MvPolynomial (Fin n) ℚ ⧸ (p t).map (ratMap n)) i 1 k :=
      fun i _ ↦ congrFun (ratQuotientCrtEquiv_qbar I p hp_inj hp_range q r hqr i) k
    rw [Finset.sum_congr rfl hterm]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Pi.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hi))]
    · rw [ite_eq_right hkj]
      rw [Finset.sum_eq_single k]
      · rw [Pi.single_eq_same]
      · intro i _ hik; rw [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro hk; exact absurd (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) hk
  have hmem_mk : ∀ g : MvPolynomial (Fin n) ℤ, Ideal.Quotient.mk I g ∈ J ↔ g ∈ p j := by
    intro g
    have hι_mk : ((ι.toIntAlgHom.rangeRestrict.toRingHom (Ideal.Quotient.mk I g) :
        ι.toIntAlgHom.range) : MvPolynomial (Fin n) ℚ ⧸ I_Q) =
        Ideal.Quotient.mk I_Q (ratMap n g) := Ideal.quotientMap_mk (H := Ideal.le_comap_map)
    rw [Ideal.mem_comap, mem_cornerIdeal_iff, hι_mk]
    have hcrt : (∑ i ∈ Finset.univ.erase j, Ideal.Quotient.mk I_Q (q i)) *
          Ideal.Quotient.mk I_Q (ratMap n g) =
        Ideal.Quotient.mk I_Q (ratMap n g) ↔
        eCRT ((∑ i ∈ Finset.univ.erase j, Ideal.Quotient.mk I_Q (q i)) *
          Ideal.Quotient.mk I_Q (ratMap n g)) =
        eCRT (Ideal.Quotient.mk I_Q (ratMap n g)) :=
      ⟨fun h ↦ congrArg eCRT h, fun h ↦ eCRT.injective h⟩
    rw [hcrt, map_mul, funext_iff]
    constructor
    · intro h
      have hj := h j
      rw [Pi.mul_apply, hf_crt j, ite_eq_left rfl, zero_mul, ratQuotientCrtEquiv_mk] at hj
      rw [← hm_comap, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hj.symm
    · intro hg k
      rw [Pi.mul_apply, hf_crt k, ratQuotientCrtEquiv_mk]
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left rfl, zero_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg)).symm
      · rw [ite_eq_right hkj, one_mul]
  have hcomap_eq : J.comap (Ideal.Quotient.mk I) = p j := by
    ext g; simp only [Ideal.mem_comap, hmem_mk]
  have hJ_eq : J = (p j).map (Ideal.Quotient.mk I) := by
    ext x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hmem_mk]
    have hcm : ((p j).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p j := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp_min.le]
    exact ⟨fun hg ↦ Ideal.mem_map_of_mem _ hg, fun hg ↦ hcm ▸ hg⟩
  exact ⟨hJ_eq, hcomap_eq⟩

/-- Partial-subset helper for iterative unit-group computation: for any subset `S` of minimal
primes of a reduced torsion-free finite `ℤ`-algebra `ℤ[x₁,…,xₙ] ⧸ I`, the partial intersection
`I_S = ⨅ i ∈ S, p i` again defines a reduced torsion-free finite `ℤ`-algebra whose minimal primes
are exactly `{p i | i ∈ S}`. -/
theorem torsion_free_subset_minimalPrimes {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_range : Set.range p = I.minimalPrimes)
    (S : Finset (Fin m)) :
    let I_S := ⨅ i ∈ S, p i
    IsReduced (MvPolynomial (Fin n) ℤ ⧸ I_S) ∧
    Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I_S) ∧
    Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I_S) ∧
    I_S.minimalPrimes = p '' (S : Set (Fin m)) := by
  intro I_S
  have hp_min : ∀ i, p i ∈ I.minimalPrimes := fun i ↦ hp_range ▸ ⟨i, rfl⟩
  have hp_prime : ∀ i, (p i).IsPrime := fun i ↦ (hp_min i).isPrime
  have hp_C : ∀ i, (p i).comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥ :=
    fun i ↦ minimalPrime_comap_C_eq_bot_of_torsionFree (hp_min i)
  have hI_le : I ≤ I_S := by
    rw [ideal_eq_iInf_minimalPrimes_of_isReduced I p hp_range]
    exact le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le p i
  have hRed : IsReduced (MvPolynomial (Fin n) ℤ ⧸ I_S) := by
    refine ⟨fun x ⟨k, hxk⟩ ↦ ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hxk
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
    intro i
    rw [Ideal.mem_iInf]
    intro hiS
    have hfk : f ^ k ∈ p i := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hxk i) hiS
    exact (hp_prime i).mem_of_pow_mem k hfk
  have hTF : Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I_S) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {d x} hdx ↦ ?_
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : C d * f ∈ I_S := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        have hC : Ideal.Quotient.mk I_S (C d) = (d : MvPolynomial (Fin n) ℤ ⧸ I_S) := by
          rw [← map_intCast (Ideal.Quotient.mk I_S)]; rfl
        rwa [hC, ← zsmul_eq_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
      intro i
      rw [Ideal.mem_iInf]
      intro hiS
      have hmi : C d * f ∈ p i := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem i) hiS
      have hd_notMem : C d ∉ p i := by
        intro hc
        have : d ∈ (p i).comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) := hc
        rw [hp_C i, Ideal.mem_bot] at this
        exact hd this
      exact ((hp_prime i).mem_or_mem hmi).resolve_left hd_notMem
  have hFin : Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I_S) :=
    Module.Finite.of_surjective (Ideal.Quotient.factor hI_le).toIntAlgHom.toLinearMap
      (Ideal.Quotient.factor_surjective hI_le)
  have hMin : I_S.minimalPrimes = p '' (S : Set (Fin m)) := by
    ext Q
    constructor
    · intro hQ
      have hinf_eq : S.inf p = I_S := Finset.inf_eq_iInf S p
      have hle : S.inf p ≤ Q := hinf_eq.symm ▸ hQ.le
      obtain ⟨i, hiS, hpiQ⟩ := hQ.isPrime.inf_le'.mp hle
      have hIS_le_pi : I_S ≤ p i := iInf_le_of_le i (iInf_le_of_le hiS le_rfl)
      have hQ_le_pi : Q ≤ p i := hQ.2 ⟨hp_prime i, hIS_le_pi⟩ hpiQ
      exact ⟨i, hiS, le_antisymm hpiQ hQ_le_pi⟩
    · rintro ⟨i, hiS, rfl⟩
      refine ⟨⟨hp_prime i, iInf_le_of_le i (iInf_le_of_le hiS le_rfl)⟩, ?_⟩
      rintro Q ⟨hQprime, hIS_le_Q⟩ hQ_le_pi
      exact (hp_min i).2 ⟨hQprime, hI_le.trans hIS_le_Q⟩ hQ_le_pi
  exact ⟨hRed, hTF, hFin, hMin⟩

/-! ### Corollary `\label{alg:unit_group_torsion_free}`: polynomial-quotient gluing -/

private lemma gluing_step_abstract {P A : Type*} [CommRing P] [CommRing A]
    {I_step I_prev p_last : Ideal P} (hle_prev : I_step ≤ I_prev) (hle_last : I_step ≤ p_last)
    (ι : (P ⧸ I_step) →+* A) (hι_inj : Function.Injective ι)
    {f_bar q_bar : A} (hf_idem : IsIdempotentElem f_bar) (hq_idem : IsIdempotentElem q_bar)
    (hsum : f_bar + q_bar = 1) (hmul : f_bar * q_bar = 0)
    (hJ_last_comap :
      ((cornerIdeal hf_idem ι.toIntAlgHom.range).comap ι.toIntAlgHom.rangeRestrict.toRingHom).comap
        (Ideal.Quotient.mk I_step) = p_last)
    (hJ_prev_comap :
      ((cornerIdeal hq_idem ι.toIntAlgHom.range).comap ι.toIntAlgHom.rangeRestrict.toRingHom).comap
        (Ideal.Quotient.mk I_step) = I_prev)
    {k l : ℕ} (g : Fin k → (P ⧸ I_prev)ˣ) (h : Fin l → (P ⧸ p_last)ˣ)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hh : Subgroup.closure (Set.range h) = ⊤)
    (B : Set (Fin (k + l) → ℤ))
    (hB : Submodule.span ℤ B =
      exponentLattice
        (Fin.append
          (Units.map (Ideal.Quotient.factor (le_sup_left : I_prev ≤ I_prev ⊔ p_last)).toMonoidHom
            ∘ g)
          (fun t ↦
            (Units.map (Ideal.Quotient.factor (le_sup_right : p_last ≤ I_prev ⊔ p_last)).toMonoidHom
              (h t))⁻¹))) :
    (∀ b ∈ B, ∃! u : (P ⧸ I_step)ˣ,
      Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u =
        ∏ i : Fin k, g i ^ b (Fin.castAdd l i) ∧
      Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u =
        ∏ t : Fin l, h t ^ b (Fin.natAdd k t) ∧
      ∀ (gp hp : P),
        Ideal.Quotient.mk I_prev gp =
          ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (P ⧸ I_prev)ˣ) : P ⧸ I_prev) →
        Ideal.Quotient.mk p_last hp =
          ((∏ t : Fin l, h t ^ b (Fin.natAdd k t) : (P ⧸ p_last)ˣ) : P ⧸ p_last) →
        ι (u : P ⧸ I_step) =
          f_bar * ι (Ideal.Quotient.mk I_step gp) + q_bar * ι (Ideal.Quotient.mk I_step hp)) ∧
    Subgroup.closure
      {u : (P ⧸ I_step)ˣ | ∃ b ∈ B,
        Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u =
          ∏ i : Fin k, g i ^ b (Fin.castAdd l i) ∧
        Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u =
          ∏ t : Fin l, h t ^ b (Fin.natAdd k t)} = ⊤ := by
  let J := I_prev ⊔ p_last
  let 𝒪 : Subalgebra ℤ A := ι.toIntAlgHom.range
  let eR : (P ⧸ I_step) ≃+* 𝒪 := (AlgEquiv.ofInjective ι.toIntAlgHom hι_inj).toRingEquiv
  have heR_coe : ∀ x : P ⧸ I_step, ((eR x : 𝒪) : A) = ι x := fun _ ↦ rfl
  let ψ₁ : P →+* cornerOrder hf_idem 𝒪 :=
    (cornerOrderProj hf_idem 𝒪).comp (eR.toRingHom.comp (Ideal.Quotient.mk I_step))
  have hψ₁_surj : Function.Surjective ψ₁ :=
    (cornerOrderProj_surjective hf_idem 𝒪).comp (eR.surjective.comp Ideal.Quotient.mk_surjective)
  have hψ₁_ker : RingHom.ker ψ₁ = I_prev := by
    ext x
    rw [RingHom.mem_ker]
    change cornerOrderProj hf_idem 𝒪 (eR (Ideal.Quotient.mk I_step x)) = 0 ↔ x ∈ I_prev
    rw [← RingHom.mem_ker, ker_cornerOrderProj_eq_cornerIdeal hf_idem hq_idem hsum hmul 𝒪]
    rw [← hJ_prev_comap, Ideal.mem_comap, Ideal.mem_comap]
    rfl
  let e₁ : (P ⧸ I_prev) ≃+* cornerOrder hf_idem 𝒪 :=
    (Ideal.quotEquivOfEq hψ₁_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ₁_surj)
  have he₁_mk : ∀ x : P,
      e₁ (Ideal.Quotient.mk I_prev x) =
        cornerOrderProj hf_idem 𝒪 (eR (Ideal.Quotient.mk I_step x)) := fun x ↦ by
    dsimp only [e₁]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  let ψ₂ : P →+* cornerOrder hq_idem 𝒪 :=
    (cornerOrderProj hq_idem 𝒪).comp (eR.toRingHom.comp (Ideal.Quotient.mk I_step))
  have hψ₂_surj : Function.Surjective ψ₂ :=
    (cornerOrderProj_surjective hq_idem 𝒪).comp (eR.surjective.comp Ideal.Quotient.mk_surjective)
  have hψ₂_ker : RingHom.ker ψ₂ = p_last := by
    ext x
    rw [RingHom.mem_ker]
    change cornerOrderProj hq_idem 𝒪 (eR (Ideal.Quotient.mk I_step x)) = 0 ↔ x ∈ p_last
    rw [← RingHom.mem_ker,
      ker_cornerOrderProj_eq_cornerIdeal hq_idem hf_idem (by rwa [add_comm]) (by rwa [mul_comm]) 𝒪]
    rw [← hJ_last_comap, Ideal.mem_comap, Ideal.mem_comap]
    rfl
  let e₂ : (P ⧸ p_last) ≃+* cornerOrder hq_idem 𝒪 :=
    (Ideal.quotEquivOfEq hψ₂_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ₂_surj)
  have he₂_mk : ∀ x : P,
      e₂ (Ideal.Quotient.mk p_last x) =
        cornerOrderProj hq_idem 𝒪 (eR (Ideal.Quotient.mk I_step x)) := fun x ↦ by
    dsimp only [e₂]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  let πJ : P →+* 𝒪 ⧸ glueIdeal hf_idem hq_idem 𝒪 :=
    (Ideal.Quotient.mk (glueIdeal hf_idem hq_idem 𝒪)).comp
      (eR.toRingHom.comp (Ideal.Quotient.mk I_step))
  have hπJ_surj : Function.Surjective πJ :=
    Ideal.Quotient.mk_surjective.comp (eR.surjective.comp Ideal.Quotient.mk_surjective)
  have hπJ_ker : RingHom.ker πJ = J := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (glueIdeal hf_idem hq_idem 𝒪) (eR (Ideal.Quotient.mk I_step x)) = 0 ↔
      x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem, glueIdeal_def, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain ⟨ux, hux⟩ := eR.surjective u
      obtain ⟨vx, hvx⟩ := eR.surjective v
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ux
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective vx
      have ha : a ∈ p_last := by
        rw [← hJ_last_comap, Ideal.mem_comap, Ideal.mem_comap]
        exact hux ▸ hu
      have hb : b ∈ I_prev := by
        rw [← hJ_prev_comap, Ideal.mem_comap, Ideal.mem_comap]
        exact hvx ▸ hv
      have hdiff : x - (a + b) ∈ I_step := by
        apply Ideal.Quotient.eq.mp
        apply eR.injective
        rw [map_add, map_add, hux, hvx, huv]
      have hxb : x = (x - (a + b) + b) + a := by ring
      rw [hxb]
      exact Submodule.add_mem_sup (I_prev.add_mem (hle_prev hdiff) hb) ha
    · intro hx
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨b, hb, a, ha, rfl⟩
      refine ⟨eR (Ideal.Quotient.mk I_step a), ?_, eR (Ideal.Quotient.mk I_step b), ?_, ?_⟩
      · rw [← hJ_last_comap, Ideal.mem_comap, Ideal.mem_comap] at ha; exact ha
      · rw [← hJ_prev_comap, Ideal.mem_comap, Ideal.mem_comap] at hb; exact hb
      · rw [add_comm, map_add, map_add]
  let eJ : (P ⧸ J) ≃+* (𝒪 ⧸ glueIdeal hf_idem hq_idem 𝒪) :=
    (Ideal.quotEquivOfEq hπJ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπJ_surj)
  have heJ_mk : ∀ x : P,
      eJ (Ideal.Quotient.mk J x) =
        Ideal.Quotient.mk (glueIdeal hf_idem hq_idem 𝒪) (eR (Ideal.Quotient.mk I_step x)) :=
    fun x ↦ by
      dsimp only [eJ]
      rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
        RingHom.quotientKerEquivOfSurjective_apply_mk]
      rfl
  have hcomm₁ : ∀ x : P ⧸ I_prev,
      glueHomLeft hf_idem hq_idem hsum hmul 𝒪 (e₁ x) =
        eJ (Ideal.Quotient.factor (le_sup_left : I_prev ≤ J) x) := fun x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [he₁_mk, glueHomLeft_proj, Ideal.Quotient.factor_mk, heJ_mk]
  have hcomm₂ : ∀ x : P ⧸ p_last,
      glueHomRight hf_idem hq_idem hsum hmul 𝒪 (e₂ x) =
        eJ (Ideal.Quotient.factor (le_sup_right : p_last ≤ J) x) := fun x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [he₂_mk, glueHomRight_proj, Ideal.Quotient.factor_mk, heJ_mk]
  let g' : Fin k → (cornerOrder hf_idem 𝒪)ˣ := Units.mapEquiv e₁.toMulEquiv ∘ g
  let h' : Fin l → (cornerOrder hq_idem 𝒪)ˣ := Units.mapEquiv e₂.toMulEquiv ∘ h
  have hg' : Subgroup.closure (Set.range g') = ⊤ := by
    rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, hg]
    exact Subgroup.map_top_of_surjective _ (Units.mapEquiv e₁.toMulEquiv).surjective
  have hh' : Subgroup.closure (Set.range h') = ⊤ := by
    rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, hh]
    exact Subgroup.map_top_of_surjective _ (Units.mapEquiv e₂.toMulEquiv).surjective
  have hlat_eq :
      exponentLattice (R := 𝒪 ⧸ glueIdeal hf_idem hq_idem 𝒪)
        (Fin.append
          (Units.map (glueHomLeft hf_idem hq_idem hsum hmul 𝒪).toMonoidHom ∘ g')
          (fun t ↦ (Units.map (glueHomRight hf_idem hq_idem hsum hmul 𝒪).toMonoidHom (h' t))⁻¹)) =
      exponentLattice
        (Fin.append
          (Units.map (Ideal.Quotient.factor (le_sup_left : I_prev ≤ J)).toMonoidHom ∘ g)
          (fun t ↦
            (Units.map (Ideal.Quotient.factor (le_sup_right : p_last ≤ J)).toMonoidHom
              (h t))⁻¹)) := by
    have hmap := exponentLattice_map_ringEquiv (S := 𝒪 ⧸ glueIdeal hf_idem hq_idem 𝒪) eJ
      (Fin.append
        (Units.map (Ideal.Quotient.factor (le_sup_left : I_prev ≤ J)).toMonoidHom ∘ g)
        (fun t ↦
          (Units.map (Ideal.Quotient.factor (le_sup_right : p_last ≤ J)).toMonoidHom (h t))⁻¹))
    rw [← hmap]
    congr 1
    funext idx
    refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
    · simp only [Fin.append_left, Function.comp_apply, g']
      apply Units.ext
      exact hcomm₁ (g i)
    · simp only [Fin.append_right, Function.comp_apply, h', map_inv]
      congr 1
      apply Units.ext
      exact hcomm₂ (h t)
  obtain ⟨huniq_O, hgen_O⟩ :=
    order_units_step_exponentLattice hf_idem hq_idem hsum hmul 𝒪 g' h' hg' hh' B
      (hB.trans hlat_eq.symm)
  have hproj₁ : ∀ u : (P ⧸ I_step)ˣ,
      Units.map (cornerOrderProj hf_idem 𝒪).toMonoidHom (Units.mapEquiv eR.toMulEquiv u) =
        Units.mapEquiv e₁.toMulEquiv (Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u) :=
    fun u ↦ by
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : P ⧸ I_step)
      apply Units.ext
      change cornerOrderProj hf_idem 𝒪 (eR (u : P ⧸ I_step)) =
        e₁ (Ideal.Quotient.factor hle_prev (u : P ⧸ I_step))
      rw [← hf, Ideal.Quotient.factor_mk, he₁_mk]
  have hproj₂ : ∀ u : (P ⧸ I_step)ˣ,
      Units.map (cornerOrderProj hq_idem 𝒪).toMonoidHom (Units.mapEquiv eR.toMulEquiv u) =
        Units.mapEquiv e₂.toMulEquiv (Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u) :=
    fun u ↦ by
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : P ⧸ I_step)
      apply Units.ext
      change cornerOrderProj hq_idem 𝒪 (eR (u : P ⧸ I_step)) =
        e₂ (Ideal.Quotient.factor hle_last (u : P ⧸ I_step))
      rw [← hf, Ideal.Quotient.factor_mk, he₂_mk]
  have hcond_iff : ∀ (u : (P ⧸ I_step)ˣ) (b : Fin (k + l) → ℤ),
      (((Units.mapEquiv eR.toMulEquiv u : 𝒪ˣ) : 𝒪) : A) =
        ((∏ i : Fin k, g' i ^ b (Fin.castAdd l i) : (cornerOrder hf_idem 𝒪)ˣ) :
          cornerOrder hf_idem 𝒪).1.1 +
        ((∏ t : Fin l, h' t ^ b (Fin.natAdd k t) : (cornerOrder hq_idem 𝒪)ˣ) :
          cornerOrder hq_idem 𝒪).1.1 ↔
      Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u =
        ∏ i : Fin k, g i ^ b (Fin.castAdd l i) ∧
      Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u =
        ∏ t : Fin l, h t ^ b (Fin.natAdd k t) := by
    intro u b
    have hprod₁ : ∏ i : Fin k, g' i ^ b (Fin.castAdd l i) =
        Units.mapEquiv e₁.toMulEquiv (∏ i : Fin k, g i ^ b (Fin.castAdd l i)) := by
      simp [g', map_prod, map_zpow]
    have hprod₂ : ∏ t : Fin l, h' t ^ b (Fin.natAdd k t) =
        Units.mapEquiv e₂.toMulEquiv (∏ t : Fin l, h t ^ b (Fin.natAdd k t)) := by
      simp [h', map_prod, map_zpow]
    constructor
    · intro hval
      constructor
      · apply (Units.mapEquiv e₁.toMulEquiv).injective
        rw [← hproj₁, ← hprod₁]
        apply Units.ext; apply Subtype.ext; apply Subtype.ext
        change ((cornerOrderProj hf_idem 𝒪 (Units.mapEquiv eR.toMulEquiv u : 𝒪) :
            cornerOrder hf_idem 𝒪).1).1 = _
        rw [coe_cornerOrderProj, hval, mul_add]
        have h1 : f_bar * ((∏ i : Fin k, g' i ^ b (Fin.castAdd l i) : (cornerOrder hf_idem 𝒪)ˣ) :
            cornerOrder hf_idem 𝒪).1.1 = _ := hf_idem.mul_corner_val _
        have h2 : f_bar * ((∏ t : Fin l, h' t ^ b (Fin.natAdd k t) : (cornerOrder hq_idem 𝒪)ˣ) :
            cornerOrder hq_idem 𝒪).1.1 = 0 := by
          rw [← hq_idem.mul_corner_val _, ← mul_assoc, hmul, zero_mul]
        rw [h1, h2, add_zero]
      · apply (Units.mapEquiv e₂.toMulEquiv).injective
        rw [← hproj₂, ← hprod₂]
        apply Units.ext; apply Subtype.ext; apply Subtype.ext
        change ((cornerOrderProj hq_idem 𝒪 (Units.mapEquiv eR.toMulEquiv u : 𝒪) :
            cornerOrder hq_idem 𝒪).1).1 = _
        rw [coe_cornerOrderProj, hval, mul_add]
        have h1 : q_bar * ((∏ i : Fin k, g' i ^ b (Fin.castAdd l i) : (cornerOrder hf_idem 𝒪)ˣ) :
            cornerOrder hf_idem 𝒪).1.1 = 0 := by
          rw [← hf_idem.mul_corner_val _, ← mul_assoc, mul_comm q_bar f_bar, hmul, zero_mul]
        have h2 : q_bar * ((∏ t : Fin l, h' t ^ b (Fin.natAdd k t) : (cornerOrder hq_idem 𝒪)ˣ) :
            cornerOrder hq_idem 𝒪).1.1 = _ := hq_idem.mul_corner_val _
        rw [h1, h2, zero_add]
    · rintro ⟨h1, h2⟩
      rw [hprod₁, hprod₂, ← h1, ← h2, ← hproj₁, ← hproj₂]
      have hL : ((Units.map (cornerOrderProj hf_idem 𝒪).toMonoidHom
          (Units.mapEquiv eR.toMulEquiv u) : (cornerOrder hf_idem 𝒪)ˣ) :
          cornerOrder hf_idem 𝒪).1.1 =
          f_bar * (((Units.mapEquiv eR.toMulEquiv u : 𝒪ˣ) : 𝒪) : A) :=
        coe_cornerOrderProj hf_idem 𝒪 _
      have hR : ((Units.map (cornerOrderProj hq_idem 𝒪).toMonoidHom
          (Units.mapEquiv eR.toMulEquiv u) : (cornerOrder hq_idem 𝒪)ˣ) :
          cornerOrder hq_idem 𝒪).1.1 =
          q_bar * (((Units.mapEquiv eR.toMulEquiv u : 𝒪ˣ) : 𝒪) : A) :=
        coe_cornerOrderProj hq_idem 𝒪 _
      rw [hL, hR, ← add_mul, hsum, one_mul]
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · obtain ⟨uO, huO, huO_uniq⟩ := huniq_O b hb
    let u := (Units.mapEquiv eR.toMulEquiv).symm uO
    have hu_val : (((Units.mapEquiv eR.toMulEquiv u : 𝒪ˣ) : 𝒪) : A) =
        ((∏ i : Fin k, g' i ^ b (Fin.castAdd l i) : (cornerOrder hf_idem 𝒪)ˣ) :
          cornerOrder hf_idem 𝒪).1.1 +
        ((∏ t : Fin l, h' t ^ b (Fin.natAdd k t) : (cornerOrder hq_idem 𝒪)ˣ) :
          cornerOrder hq_idem 𝒪).1.1 := by
      simpa [u] using huO
    have ⟨hu1, hu2⟩ := (hcond_iff u b).mp hu_val
    refine ⟨u, ⟨hu1, hu2, fun gp hp hgp hhp ↦ ?_⟩, fun v ⟨hv1, hv2, _⟩ ↦ ?_⟩
    · have hprod₁ : ((∏ i : Fin k, g' i ^ b (Fin.castAdd l i) : (cornerOrder hf_idem 𝒪)ˣ) :
          cornerOrder hf_idem 𝒪).1.1 = f_bar * ι (Ideal.Quotient.mk I_step gp) := by
        have h1 : ∏ i : Fin k, g' i ^ b (Fin.castAdd l i) =
            Units.mapEquiv e₁.toMulEquiv (∏ i : Fin k, g i ^ b (Fin.castAdd l i)) := by
          simp [g', map_prod, map_zpow]
        rw [h1, Units.coe_mapEquiv]
        change (e₁ _).1.1 = _
        rw [← hgp, he₁_mk, coe_cornerOrderProj, heR_coe]
      have hprod₂ : ((∏ t : Fin l, h' t ^ b (Fin.natAdd k t) : (cornerOrder hq_idem 𝒪)ˣ) :
          cornerOrder hq_idem 𝒪).1.1 = q_bar * ι (Ideal.Quotient.mk I_step hp) := by
        have h2 : ∏ t : Fin l, h' t ^ b (Fin.natAdd k t) =
            Units.mapEquiv e₂.toMulEquiv (∏ t : Fin l, h t ^ b (Fin.natAdd k t)) := by
          simp [h', map_prod, map_zpow]
        rw [h2, Units.coe_mapEquiv]
        change (e₂ _).1.1 = _
        rw [← hhp, he₂_mk, coe_cornerOrderProj, heR_coe]
      rw [← hprod₁, ← hprod₂, ← hu_val]
      rfl
    · apply (Units.mapEquiv eR.toMulEquiv).injective
      rw [show Units.mapEquiv eR.toMulEquiv u = uO from
        (Units.mapEquiv eR.toMulEquiv).apply_symm_apply uO]
      exact huO_uniq (Units.mapEquiv eR.toMulEquiv v) ((hcond_iff v b).mpr ⟨hv1, hv2⟩)
  · have himg :
        Units.mapEquiv eR.toMulEquiv ''
          {u : (P ⧸ I_step)ˣ | ∃ b ∈ B,
            Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u =
              ∏ i : Fin k, g i ^ b (Fin.castAdd l i) ∧
            Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u =
              ∏ t : Fin l, h t ^ b (Fin.natAdd k t)} =
        {w : 𝒪ˣ | ∃ b ∈ B, ((w : 𝒪) : A) =
          ((∏ i : Fin k, g' i ^ b (Fin.castAdd l i) : (cornerOrder hf_idem 𝒪)ˣ) :
            cornerOrder hf_idem 𝒪).1.1 +
          ((∏ t : Fin l, h' t ^ b (Fin.natAdd k t) : (cornerOrder hq_idem 𝒪)ˣ) :
            cornerOrder hq_idem 𝒪).1.1} := by
      ext w
      constructor
      · rintro ⟨u, ⟨b, hb, h1, h2⟩, rfl⟩
        exact ⟨b, hb, (hcond_iff u b).mpr ⟨h1, h2⟩⟩
      · rintro ⟨b, hb, hw⟩
        refine ⟨(Units.mapEquiv eR.toMulEquiv).symm w, ⟨b, hb, (hcond_iff _ b).mp ?_⟩,
          (Units.mapEquiv eR.toMulEquiv).apply_symm_apply w⟩
        simpa using hw
    apply Subgroup.map_injective (f := (Units.mapEquiv eR.toMulEquiv).toMonoidHom)
      (Units.mapEquiv eR.toMulEquiv).injective
    rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, himg, hgen_O,
      Subgroup.map_top_of_surjective (Units.mapEquiv eR.toMulEquiv).toMonoidHom
        (Units.mapEquiv eR.toMulEquiv).surjective]

/-- Single polynomial-quotient gluing step of Corollary `\label{alg:unit_group_torsion_free}`:
given minimal primes `p : Fin (j + 1) → Ideal P` of a reduced torsion-free finite `ℤ`-algebra
`R_{j+1} = P ⧸ I_{j+1}` with `I_j = ⨅ i : Fin j, p i.castSucc`, `I_{j+1} = I_j ⊓ p (Fin.last j)`,
and gluing ideal `J = I_j ⊔ p (Fin.last j)`, together with idempotent lifts `q, r` for `p`,
unit-generating tuples `g : Fin k → (P ⧸ I_j)ˣ` and `h : Fin l → (P ⧸ p (Fin.last j))ˣ`, and a
`ℤ`-generating set `B` of the exponent lattice of `(ḡ_1,…,ḡ_k, h̄_1⁻¹, …, h̄_l⁻¹)` in `P ⧸ J`,
each `b ∈ B` produces a unique unit `u_b ∈ (P ⧸ I_{j+1})ˣ` satisfying
`ι(u_b) = f̄ · ι₁(∏ g_i^{b_i}) + q̄_j · ι₂(∏ h_r^{b_{k+r}})` in `ℚ[x₁,…,xₙ] ⧸ I_{j+1}ℚ[x₁,…,xₙ]`,
and `{u_b | b ∈ B}` generates `(P ⧸ I_{j+1})ˣ`. -/
theorem torsion_free_gluing_step_correct {n j : ℕ}
    (I_step : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I_step)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I_step)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I_step)]
    (p : Fin (j + 1) → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I_step.minimalPrimes)
    (q r : Fin (j + 1) → MvPolynomial (Fin n) ℚ)
    (hqr : ∀ i : Fin (j + 1),
      q i ∈ (⨅ (t : Fin (j + 1)) (_ : t ≠ i), (p t).map (ratMap n)) ∧
      r i ∈ (p i).map (ratMap n) ∧ q i + r i = 1) :
    let I_prev := ⨅ i : Fin j, p i.castSucc
    let p_last := p (Fin.last j)
    let J := I_prev ⊔ p_last
    let hle_prev : I_step ≤ I_prev := by
      rw [ideal_eq_iInf_minimalPrimes_of_isReduced I_step p hp_range]
      exact le_iInf fun i ↦ iInf_le p i.castSucc
    let hle_last : I_step ≤ p_last := by
      rw [ideal_eq_iInf_minimalPrimes_of_isReduced I_step p hp_range]
      exact iInf_le p (Fin.last j)
    let I_Q := I_step.map (ratMap n)
    let ι : (MvPolynomial (Fin n) ℤ ⧸ I_step) →+* (MvPolynomial (Fin n) ℚ ⧸ I_Q) :=
      Ideal.quotientMap I_Q (ratMap n) Ideal.le_comap_map
    let f_bar : MvPolynomial (Fin n) ℚ ⧸ I_Q :=
      ∑ i : Fin j, Ideal.Quotient.mk I_Q (q i.castSucc)
    let q_bar : MvPolynomial (Fin n) ℚ ⧸ I_Q :=
      Ideal.Quotient.mk I_Q (q (Fin.last j))
    ∀ {k l : ℕ} (g : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I_prev)ˣ)
      (h : Fin l → (MvPolynomial (Fin n) ℤ ⧸ p_last)ˣ),
      Subgroup.closure (Set.range g) = ⊤ →
      Subgroup.closure (Set.range h) = ⊤ →
      ∀ (B : Set (Fin (k + l) → ℤ)),
        Submodule.span ℤ B =
          exponentLattice
            (Fin.append
              (Units.map (Ideal.Quotient.factor (le_sup_left : I_prev ≤ J)).toMonoidHom ∘ g)
              (fun t ↦
                (Units.map (Ideal.Quotient.factor (le_sup_right : p_last ≤ J)).toMonoidHom
                  (h t))⁻¹)) →
        (∀ b ∈ B, ∃! u : (MvPolynomial (Fin n) ℤ ⧸ I_step)ˣ,
          Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u =
            ∏ i : Fin k, g i ^ b (Fin.castAdd l i) ∧
          Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u =
            ∏ t : Fin l, h t ^ b (Fin.natAdd k t) ∧
          ∀ (gp : MvPolynomial (Fin n) ℤ) (hp : MvPolynomial (Fin n) ℤ),
            Ideal.Quotient.mk I_prev gp =
              ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) :
                (MvPolynomial (Fin n) ℤ ⧸ I_prev)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I_prev) →
            Ideal.Quotient.mk p_last hp =
              ((∏ t : Fin l, h t ^ b (Fin.natAdd k t) :
                (MvPolynomial (Fin n) ℤ ⧸ p_last)ˣ) : MvPolynomial (Fin n) ℤ ⧸ p_last) →
            ι (u : MvPolynomial (Fin n) ℤ ⧸ I_step) =
              f_bar * Ideal.Quotient.mk I_Q (ratMap n gp) +
              q_bar * Ideal.Quotient.mk I_Q (ratMap n hp)) ∧
        Subgroup.closure
          {u : (MvPolynomial (Fin n) ℤ ⧸ I_step)ˣ | ∃ b ∈ B,
            Units.map (Ideal.Quotient.factor hle_prev).toMonoidHom u =
              ∏ i : Fin k, g i ^ b (Fin.castAdd l i) ∧
            Units.map (Ideal.Quotient.factor hle_last).toMonoidHom u =
              ∏ t : Fin l, h t ^ b (Fin.natAdd k t)} = ⊤ := by
  intro I_prev p_last J hle_prev hle_last I_Q ι f_bar q_bar k l g h hg hh B hB
  have hcomp_prim := torsion_free_idempotents_complete_primitive I_step p hp_inj hp_range q r hqr
  have hcompl := hcomp_prim.1
  have hf_sum : f_bar = ∑ i ∈ Finset.univ.erase (Fin.last j), Ideal.Quotient.mk I_Q (q i) := by
    have hmap : Finset.univ.erase (Fin.last j) =
        Finset.univ.map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp [Fin.castSucc_ne_last]
      · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ Fin.castSucc_ne_last i⟩
    rw [hmap, Finset.sum_map]
    rfl
  have hf_idem : IsIdempotentElem f_bar := by
    rw [hf_sum]
    exact hcompl.toOrthogonalIdempotents.isIdempotentElem_sum
  have hq_idem : IsIdempotentElem q_bar := hcompl.idem (Fin.last j)
  have hsum : f_bar + q_bar = 1 := by
    have h1 := hcompl.complete
    rw [Fin.sum_univ_castSucc] at h1
    exact h1
  have hmul : f_bar * q_bar = 0 := by
    rw [hf_sum, mul_comm]
    exact hcompl.toOrthogonalIdempotents.mul_sum_of_notMem (by simp)
  let 𝒪 : Subalgebra ℤ (MvPolynomial (Fin n) ℚ ⧸ I_Q) := ι.toIntAlgHom.range
  have hι_inj : Function.Injective ι := (torsion_free_rat_quotient_props I_step).2.2.2.1
  have hJ_last_comap :
      ((cornerIdeal hf_idem 𝒪).comap ι.toIntAlgHom.rangeRestrict.toRingHom).comap
        (Ideal.Quotient.mk I_step) = p_last := by
    have h := (torsion_free_complement_cornerIdeal_eq I_step p hp_inj hp_range q r hqr
      (Fin.last j)).2
    have hci : cornerIdeal hf_idem 𝒪 =
        cornerIdeal (hcompl.toOrthogonalIdempotents.isIdempotentElem_sum
          (s := Finset.univ.erase (Fin.last j))) 𝒪 := by
      ext a
      simp only [mem_cornerIdeal_iff, hf_sum]
      rfl
    rw [hci]
    exact h
  have hJ_prev_comap :
      ((cornerIdeal hq_idem 𝒪).comap ι.toIntAlgHom.rangeRestrict.toRingHom).comap
        (Ideal.Quotient.mk I_step) = I_prev := by
    have h : ((cornerIdeal hq_idem 𝒪).comap ι.toIntAlgHom.rangeRestrict.toRingHom).comap
        (Ideal.Quotient.mk I_step) = ⨅ (t : Fin (j + 1)) (_ : t ≠ Fin.last j), p t :=
      (torsion_free_cornerIdeal_eq I_step p hp_inj hp_range q r hqr (Fin.last j)).2
    rw [h]
    ext x
    simp only [Ideal.mem_iInf, I_prev]
    constructor
    · intro hx i
      exact hx i.castSucc (Fin.castSucc_ne_last i)
    · intro hx t ht
      refine Fin.lastCases (fun h0 ↦ absurd rfl h0) (fun i _ ↦ hx i) t ht
  obtain ⟨huniq, hgen⟩ := gluing_step_abstract hle_prev hle_last ι hι_inj hf_idem hq_idem hsum hmul
    hJ_last_comap hJ_prev_comap g h hg hh B hB
  refine ⟨fun b hb ↦ ?_, hgen⟩
  obtain ⟨u, ⟨hu1, hu2, hu3⟩, hu_uniq⟩ := huniq b hb
  have hι_mk : ∀ x : MvPolynomial (Fin n) ℤ,
      ι (Ideal.Quotient.mk I_step x) = Ideal.Quotient.mk I_Q (ratMap n x) := fun _ ↦
    Ideal.quotientMap_mk (H := Ideal.le_comap_map)
  refine ⟨u, ⟨hu1, hu2, fun gp hp hgp hhp ↦ ?_⟩, fun v ⟨hv1, hv2, hv3⟩ ↦ ?_⟩
  · rw [← hι_mk gp, ← hι_mk hp]
    exact hu3 gp hp hgp hhp
  · exact hu_uniq v ⟨hv1, hv2, fun gp hp hgp hhp ↦ by
      rw [hι_mk gp, hι_mk hp]
      exact hv3 gp hp hgp hhp⟩

/-- Multi-step iterative correctness of Corollary `\label{alg:unit_group_torsion_free}`:
for a reduced torsion-free finite `ℤ`-algebra `P ⧸ I` with `m ≥ 1` minimal primes
`p : Fin m → Ideal`, iteratively gluing generators of `(P ⧸ (p_0 ∩ ⋯ ∩ p_{j-1}))ˣ` with
generators of `(P ⧸ p_j)ˣ` via `torsion_free_gluing_step_correct` produces finite generating tuples
for every intermediate quotient `(P ⧸ (⨅ i < k, p i))ˣ` (`1 ≤ k ≤ m`), and at `k = m` yields a
finite generating tuple of `(P ⧸ I)ˣ`. -/
theorem torsion_free_unit_group_algorithm_correct {n m : ℕ} (hm : 0 < m)
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin m → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_inj : Function.Injective p)
    (hp_range : Set.range p = I.minimalPrimes) :
    (∀ k : ℕ, 1 ≤ k → (hk : k ≤ m) →
      ∃ (r : ℕ) (U : Fin r → (MvPolynomial (Fin n) ℤ ⧸
        (⨅ i : Fin k, p (Fin.castLE hk i)))ˣ),
        Subgroup.closure (Set.range U) = ⊤) ∧
    ∃ (r : ℕ) (U : Fin r → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ),
      Subgroup.closure (Set.range U) = ⊤ := by
  have hp_min : ∀ i : Fin m, p i ∈ I.minimalPrimes := fun i ↦ hp_range ▸ ⟨i, rfl⟩
  have hstep : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ m) →
      ∃ (r : ℕ) (U : Fin r → (MvPolynomial (Fin n) ℤ ⧸
        (⨅ i : Fin k, p (Fin.castLE hk i)))ˣ),
        Subgroup.closure (Set.range U) = ⊤ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ j ih =>
      intro hjm
      rcases eq_or_ne j 0 with rfl | hj0
      · have heq : (⨅ i : Fin 1, p (Fin.castLE hjm i)) = p ⟨0, hm⟩ := by
          ext x
          simp only [Ideal.mem_iInf, Fin.forall_fin_one]
          rfl
        have : (p ⟨0, hm⟩).IsPrime := (hp_min ⟨0, hm⟩).isPrime
        have : Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ p ⟨0, hm⟩) :=
          Module.Finite.of_surjective
            (Ideal.Quotient.factor (hp_min ⟨0, hm⟩).le).toIntAlgHom.toLinearMap
            (Ideal.Quotient.factor_surjective (hp_min ⟨0, hm⟩).le)
        have hfg0 : Group.FG (MvPolynomial (Fin n) ℤ ⧸ p ⟨0, hm⟩)ˣ :=
          integral_finite_int_algebra_units_fg _
        obtain ⟨r, U₀, hU₀⟩ := Group.fg_iff_exists_fin_generating_family.mp hfg0
        let eqv := Ideal.quotEquivOfEq heq.symm
        refine ⟨r, Units.mapEquiv eqv.toMulEquiv ∘ U₀, ?_⟩
        rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, hU₀]
        exact Subgroup.map_top_of_surjective _ (Units.mapEquiv eqv.toMulEquiv).surjective
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hjm' : j ≤ m := Nat.le_of_succ_le hjm
        obtain ⟨r₁, g, hg⟩ := ih hj1 hjm'
        let p_sub : Fin (j + 1) → Ideal (MvPolynomial (Fin n) ℤ) := fun i ↦ p (Fin.castLE hjm i)
        let I_sub : Ideal (MvPolynomial (Fin n) ℤ) := ⨅ i : Fin (j + 1), p_sub i
        let S : Finset (Fin m) := Finset.univ.image (Fin.castLE hjm)
        have hI_sub_eq : I_sub = ⨅ i ∈ S, p i := by
          ext x
          simp only [I_sub, p_sub, S, Ideal.mem_iInf, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun hx _ ⟨i, hi⟩ ↦ hi ▸ hx i, fun hx i ↦ hx _ ⟨i, rfl⟩⟩
        obtain ⟨hRedS, hTFS, hFinS, hMinS⟩ := torsion_free_subset_minimalPrimes I p hp_range S
        have hRed : IsReduced (MvPolynomial (Fin n) ℤ ⧸ I_sub) := hI_sub_eq ▸ hRedS
        have hTF : Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ I_sub) := hI_sub_eq ▸ hTFS
        have hFin : Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I_sub) := hI_sub_eq ▸ hFinS
        have hp_sub_inj : Function.Injective p_sub := fun a b hab ↦
          Fin.castLE_injective hjm (hp_inj hab)
        have hp_sub_range : Set.range p_sub = I_sub.minimalPrimes := by
          rw [hI_sub_eq, hMinS]
          ext Q
          simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, S, Finset.mem_image,
            Finset.mem_univ, true_and, p_sub]
          exact ⟨fun ⟨y, hy⟩ ↦ ⟨Fin.castLE hjm y, ⟨y, rfl⟩, hy⟩,
            fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, hy⟩⟩
        have : (p_sub (Fin.last j)).IsPrime := (hp_min (Fin.castLE hjm (Fin.last j))).isPrime
        have : Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ p_sub (Fin.last j)) :=
          Module.Finite.of_surjective
            (Ideal.Quotient.factor
              (hp_min (Fin.castLE hjm (Fin.last j))).le).toIntAlgHom.toLinearMap
            (Ideal.Quotient.factor_surjective (hp_min (Fin.castLE hjm (Fin.last j))).le)
        have hfg_last : Group.FG (MvPolynomial (Fin n) ℤ ⧸ p_sub (Fin.last j))ˣ :=
          integral_finite_int_algebra_units_fg _
        obtain ⟨r₂, h, hh⟩ := Group.fg_iff_exists_fin_generating_family.mp hfg_last
        obtain ⟨q, r_lift, hqr⟩ :=
          torsion_free_exists_idempotent_lifts I_sub p_sub hp_sub_inj hp_sub_range
        let I_prev := ⨅ i : Fin j, p_sub i.castSucc
        let J := I_prev ⊔ p_sub (Fin.last j)
        have hprev_eq : I_prev = ⨅ i : Fin j, p (Fin.castLE hjm' i) := rfl
        let tuple := Fin.append
          (Units.map (Ideal.Quotient.factor (le_sup_left : I_prev ≤ J)).toMonoidHom ∘ g)
          (fun t ↦
            (Units.map (Ideal.Quotient.factor (le_sup_right : p_sub (Fin.last j) ≤ J)).toMonoidHom
              (h t))⁻¹)
        have hΛ_fg : (exponentLattice tuple).FG := IsNoetherian.noetherian _
        obtain ⟨Bfin, hBfin⟩ := hΛ_fg
        obtain ⟨huniq, hgen⟩ :=
          torsion_free_gluing_step_correct I_sub p_sub hp_sub_inj hp_sub_range q r_lift hqr
            g h hg hh (Bfin : Set _) hBfin
        let eB := (Fintype.equivFin Bfin).symm
        let uOfB : Bfin → (MvPolynomial (Fin n) ℤ ⧸ I_sub)ˣ := fun b ↦ (huniq b.1 b.2).choose
        have hset_eq : Set.range (uOfB ∘ eB) =
            {u : (MvPolynomial (Fin n) ℤ ⧸ I_sub)ˣ | ∃ b ∈ (Bfin : Set (Fin (r₁ + r₂) → ℤ)),
              Units.map (Ideal.Quotient.factor (by
                rw [ideal_eq_iInf_minimalPrimes_of_isReduced I_sub p_sub hp_sub_range]
                exact le_iInf fun i ↦ iInf_le p_sub i.castSucc : I_sub ≤ I_prev)).toMonoidHom u =
                ∏ i : Fin r₁, g i ^ b (Fin.castAdd r₂ i) ∧
              Units.map (Ideal.Quotient.factor (by
                rw [ideal_eq_iInf_minimalPrimes_of_isReduced I_sub p_sub hp_sub_range]
                exact iInf_le p_sub (Fin.last j) : I_sub ≤ p_sub (Fin.last j))).toMonoidHom u =
                ∏ t : Fin r₂, h t ^ b (Fin.natAdd r₁ t)} := by
          ext u
          constructor
          · rintro ⟨idx, rfl⟩
            have hs := (huniq (eB idx).1 (eB idx).2).choose_spec.1
            exact ⟨(eB idx).1, (eB idx).2, hs.1, hs.2.1⟩
          · rintro ⟨b, hb, h1, h2⟩
            refine ⟨eB.symm ⟨b, hb⟩, ?_⟩
            simp only [Function.comp_apply, Equiv.apply_symm_apply]
            have hspec := (huniq b hb).choose_spec.1
            have hu_eq : u = uOfB ⟨b, hb⟩ := by
              apply Units.ext
              have hIsub_inf : I_sub = I_prev ⊓ p_sub (Fin.last j) := by
                rw [ideal_eq_iInf_minimalPrimes_of_isReduced I_sub p_sub hp_sub_range]
                ext y
                simp only [Ideal.mem_iInf, Ideal.mem_inf, I_prev, Fin.forall_fin_succ']
              obtain ⟨f₁, hf₁⟩ :=
                Ideal.Quotient.mk_surjective (u : MvPolynomial (Fin n) ℤ ⧸ I_sub)
              obtain ⟨f₂, hf₂⟩ := Ideal.Quotient.mk_surjective
                ((huniq b hb).choose : MvPolynomial (Fin n) ℤ ⧸ I_sub)
              change (u : MvPolynomial (Fin n) ℤ ⧸ I_sub) =
                ((huniq b hb).choose : MvPolynomial (Fin n) ℤ ⧸ I_sub)
              rw [← hf₁, ← hf₂]
              apply Ideal.Quotient.eq.mpr
              rw [hIsub_inf, Ideal.mem_inf]
              refine ⟨Ideal.Quotient.eq.mp ?_, Ideal.Quotient.eq.mp ?_⟩
              · have h1' := congrArg Units.val (h1.trans hspec.1.symm)
                change Ideal.Quotient.factor _ (u : MvPolynomial (Fin n) ℤ ⧸ I_sub) =
                  Ideal.Quotient.factor _
                    ((huniq b hb).choose : MvPolynomial (Fin n) ℤ ⧸ I_sub) at h1'
                rw [← hf₁, ← hf₂, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at h1'
                exact h1'
              · have h2' := congrArg Units.val (h2.trans hspec.2.1.symm)
                change Ideal.Quotient.factor _ (u : MvPolynomial (Fin n) ℤ ⧸ I_sub) =
                  Ideal.Quotient.factor _
                    ((huniq b hb).choose : MvPolynomial (Fin n) ℤ ⧸ I_sub) at h2'
                rw [← hf₁, ← hf₂, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at h2'
                exact h2'
            exact hu_eq.symm
        refine ⟨Fintype.card Bfin, uOfB ∘ eB, ?_⟩
        rw [hset_eq, hgen]
  refine ⟨hstep, ?_⟩
  obtain ⟨r, U_m, hU_m⟩ := hstep m hm le_rfl
  have hfull : (⨅ i : Fin m, p (Fin.castLE le_rfl i)) = I := by
    rw [ideal_eq_iInf_minimalPrimes_of_isReduced I p hp_range]
    rfl
  let eqv := Ideal.quotEquivOfEq hfull
  refine ⟨r, Units.mapEquiv eqv.toMulEquiv ∘ U_m, ?_⟩
  rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, hU_m]
  exact Subgroup.map_top_of_surjective _ (Units.mapEquiv eqv.toMulEquiv).surjective

end TorsionFreePolyQuotient

end Papers.arxiv_2405_07002
