module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2410_00611.WalshImbalance

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Cyclotomic Walsh Spectrum and Integrality of Zero-Frequency Coefficients

Cyclotomic ring-of-integers norm-form classification in $\mathbb{Z}[\zeta_p]$, the Hyun–Lee–Lee
Walsh-value structure theorem (`[Hyun16, Theorem 2]`) for $t$-plateaued $p$-ary functions in odd
characteristic, zero-frequency $d$-to-$1$ congruence properties, and Appendix A integrality of
$W_F(b, 0)$ for plateaued $d$-to-$1$ functions with $d > 2$, corresponding to Section 5.1 and
Appendix A of Lukas Kölsch and Alexandr Polujan, *The combinatorial structure and value
distributions of plateaued functions* (`arXiv:2410.00611`,
`REVISION3_publication.tex`).

## Main declarations

* **Characteristic-$2$ Walsh integrality**: `scalarWalshTransform_mem_int_of_two`,
  `walshTransform_mem_int_of_two`.
* **Hyun–Lee–Lee Walsh spectrum (`[Hyun16, Theorem 2]`)**:
  `scalarWalshTransform_eq_of_isTPlateauedScalar_odd`,
  `scalarWalshTransform_eq_rpow_of_isTPlateauedScalar_odd`.
* **Zero-frequency $d$-to-$1$ properties & integrality (`\label{lem:podd}`)**:
  `walshTransform_zero_eq_one_add_mul_of_isDToOne`,
  `walshTransform_zero_ne_zero_of_isDToOne`,
  `dvd_sub_one_of_walshTransform_zero_eq_int_of_isDToOne`,
  `walshTransform_zero_mem_int_of_isDToOne`, `lem_podd_vecSpace`.
* **Odd-characteristic non-vacuity witness**: `normQuadVec32`,
  `normQuadVec32_plateaued_dToOne_witness`.

## Source correspondence

* Section 5.1 (`\label{sec 4.1}`): Lemma 5.1 (`\label{lem:podd}`) and the $d$-to-$1$ congruence
  $W_F(b, 0) \equiv 1 \pmod d$ used in Theorem 5.2 (`\label{thm:platdto1}`).
* Appendix A (`\label{sec: Appendix}`): cyclotomic proof of Lemma 5.1 (`\label{lem:podd}`),
  including Equation `\label{eq:walshp}` and the Walsh-spectrum classification of `[Hyun16,
  Theorem 2]`, with explicit handling of $p = 2$, $p = 3$, and primes $p \ge 5$.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset NumberField

/-! ### Characteristic-$2$ Walsh Integrality -/

section CharTwoWalsh

private lemma stdAddChar_two_eq_int_cast (z : ZMod 2) :
    ZMod.stdAddChar (N := 2) z = ((if z = 0 then (1 : ℤ) else -1 : ℤ) : ℂ) := by
  have hz : z = 0 ∨ z = 1 := by revert z; decide
  rcases hz with rfl | rfl
  · simp
  · have hite : (if (1 : ZMod 2) = 0 then (1 : ℤ) else -1) = -1 := rfl
    rw [hite, Int.cast_neg, Int.cast_one]
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]

/-- Every scalar Walsh coefficient of a Boolean function $f : V \to \mathbb{F}_2$ is a rational
integer. -/
theorem scalarWalshTransform_mem_int_of_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (f : V → ZMod 2) (a : V) :
    ∃ z : ℤ, scalarWalshTransform (p := 2) BV f a = (z : ℂ) := by
  refine ⟨∑ x : V, if f x - BV a x = 0 then (1 : ℤ) else -1, ?_⟩
  rw [scalarWalshTransform_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ stdAddChar_two_eq_int_cast (f x - BV a x)

/-- Every vectorial Walsh coefficient of a map $F : V \to W$ over $\mathbb{F}_2$ is a rational
integer. -/
theorem walshTransform_mem_int_of_two {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype V]
    (BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (F : V → W) (b : W) (a : V) :
    ∃ z : ℤ, walshTransform (p := 2) BV BW F b a = (z : ℂ) := by
  rw [walshTransform_eq_scalarWalshTransform]
  exact scalarWalshTransform_mem_int_of_two BV (fun x ↦ BW b (F x)) a

end CharTwoWalsh

/-! ### Cyclotomic Norm-Form Classification in $\mathbb{Z}[\zeta_p]$ -/

section CyclotomicNormClassification

private lemma exists_isUnit_mul_pow_of_mul_eq_unit_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    {π : R} (hπ : Prime π) :
    ∀ (N : ℕ) {x y u : R}, IsUnit u → x * y = u * π ^ N →
      ∃ (v : R) (a : ℕ), IsUnit v ∧ a ≤ N ∧ x = v * π ^ a
  | 0, x, y, u, hu, hxy => by
    rw [pow_zero, mul_one] at hxy
    have hux : IsUnit x := isUnit_of_mul_isUnit_left (hxy ▸ hu)
    exact ⟨x, 0, hux, le_rfl, by simp⟩
  | N + 1, x, y, u, hu, hxy => by
    have hdvd : π ∣ x * y := ⟨u * π ^ N, by rw [hxy, pow_succ]; ring⟩
    rcases hπ.dvd_or_dvd hdvd with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · have hxy' : x' * y = u * π ^ N := mul_left_cancel₀ hπ.ne_zero (by
        calc
          π * (x' * y) = π * x' * y := by ring
          _ = u * π ^ (N + 1) := hxy
          _ = π * (u * π ^ N) := by rw [pow_succ]; ring)
      obtain ⟨v, a, hv, ha, rfl⟩ :=
        exists_isUnit_mul_pow_of_mul_eq_unit_mul_pow hπ N hu hxy'
      exact ⟨v, a + 1, hv, Nat.add_le_add_right ha 1, by rw [pow_succ]; ring⟩
    · have hxy' : x * y' = u * π ^ N := mul_left_cancel₀ hπ.ne_zero (by
        calc
          π * (x * y') = x * (π * y') := by ring
          _ = u * π ^ (N + 1) := hxy
          _ = π * (u * π ^ N) := by rw [pow_succ]; ring)
      obtain ⟨v, a, hv, ha, hx⟩ :=
        exists_isUnit_mul_pow_of_mul_eq_unit_mul_pow hπ N hu hxy'
      exact ⟨v, a, hv, Nat.le_succ_of_le ha, hx⟩

private lemma eq_of_unit_mul_pow_eq_unit_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    {π u v : R} (hπ : Prime π) (hu : IsUnit u) (hv : IsUnit v) {a b : ℕ}
    (heq : u * π ^ a = v * π ^ b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have hcancel : u = v * π ^ k * π := mul_right_cancel₀ (pow_ne_zero a hπ.ne_zero) (by
      calc
        u * π ^ a = v * π ^ (a + (k + 1)) := heq
        _ = v * π ^ k * π * π ^ a := by rw [pow_add, pow_succ]; ring)
    exact hπ.not_isUnit (isUnit_of_dvd_unit ⟨v * π ^ k, by rw [hcancel]; ring⟩ hu)
  · rfl
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
    have hcancel : v = u * π ^ k * π := mul_right_cancel₀ (pow_ne_zero b hπ.ne_zero) (by
      calc
        v * π ^ b = u * π ^ (b + (k + 1)) := heq.symm
        _ = u * π ^ k * π * π ^ b := by rw [pow_add, pow_succ]; ring)
    exact hπ.not_isUnit (isUnit_of_dvd_unit ⟨u * π ^ k, by rw [hcancel]; ring⟩ hv)

private lemma neZero_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_of_fact_prime

private lemma isCycloExt_rat (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  CyclotomicField.isCyclotomicExtension p ℚ
attribute [local instance] isCycloExt_rat

private lemma numberField_cyclo (p : ℕ) [Fact p.Prime] : NumberField (CyclotomicField p ℚ) :=
  IsCyclotomicExtension.numberField {p} ℚ (CyclotomicField p ℚ)
attribute [local instance] numberField_cyclo

private noncomputable def cycloZetaK (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ :=
  IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)

private lemma cycloZetaK_spec (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (cycloZetaK p) p :=
  IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)

private noncomputable def cycloZetaInt (p : ℕ) [Fact p.Prime] : 𝓞 (CyclotomicField p ℚ) :=
  (cycloZetaK_spec p).toInteger

private lemma cycloZetaInt_spec (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (cycloZetaInt p) p :=
  (cycloZetaK_spec p).toInteger_isPrimitiveRoot

private lemma coe_cycloZetaInt (p : ℕ) [Fact p.Prime] :
    ((cycloZetaInt p : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ) = cycloZetaK p :=
  (cycloZetaK_spec p).coe_toInteger

private lemma prime_cycloZetaInt_sub_one (p : ℕ) [Fact p.Prime] :
    Prime (cycloZetaInt p - 1) :=
  (cycloZetaK_spec p).zeta_sub_one_prime'

private lemma isPrimitiveRoot_stdAddChar_one (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, CharP.cast_eq_zero,
      AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)

private lemma minpoly_cycloZetaK (p : ℕ) [hp : Fact p.Prime] :
    minpoly ℚ (cycloZetaK p) = Polynomial.cyclotomic p ℚ :=
  ((cycloZetaK_spec p).minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hp.out.pos)).symm

private lemma aeval_stdAddChar_minpoly (p : ℕ) [hp : Fact p.Prime] :
    Polynomial.aeval (ZMod.stdAddChar (1 : ZMod p))
      (minpoly ℚ ((cycloZetaK_spec p).powerBasis ℚ).gen) = 0 := by
  rw [(cycloZetaK_spec p).powerBasis_gen ℚ, minpoly_cycloZetaK p, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact (isPrimitiveRoot_stdAddChar_one p).isRoot_cyclotomic hp.out.pos

private noncomputable def cycloEmbedC (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ →+* ℂ :=
  (((cycloZetaK_spec p).powerBasis ℚ).lift (ZMod.stdAddChar (1 : ZMod p))
    (aeval_stdAddChar_minpoly p)).toRingHom

private lemma cycloEmbedC_zetaK (p : ℕ) [Fact p.Prime] :
    cycloEmbedC p (cycloZetaK p) = ZMod.stdAddChar (1 : ZMod p) := by
  unfold cycloEmbedC
  change (((cycloZetaK_spec p).powerBasis ℚ).lift (ZMod.stdAddChar (1 : ZMod p))
    (aeval_stdAddChar_minpoly p)) (cycloZetaK p) = ZMod.stdAddChar (1 : ZMod p)
  have hgen := ((cycloZetaK_spec p).powerBasis ℚ).lift_gen (ZMod.stdAddChar (1 : ZMod p))
    (aeval_stdAddChar_minpoly p)
  rwa [(cycloZetaK_spec p).powerBasis_gen ℚ] at hgen

private lemma cycloEmbedC_zetaInt_pow (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    cycloEmbedC p
        (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) (cycloZetaInt p ^ x.val)) =
      ZMod.stdAddChar x := by
  rw [map_pow, ← RingOfIntegers.coe_eq_algebraMap, coe_cycloZetaInt, map_pow, cycloEmbedC_zetaK,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private lemma aeval_inv_minpoly (p : ℕ) [hp : Fact p.Prime] :
    Polynomial.aeval (cycloZetaK p)⁻¹
      (minpoly ℚ ((cycloZetaK_spec p).powerBasis ℚ).gen) = 0 := by
  rw [(cycloZetaK_spec p).powerBasis_gen ℚ, minpoly_cycloZetaK p, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact (cycloZetaK_spec p).inv.isRoot_cyclotomic hp.out.pos

private noncomputable def cycloConjHom (p : ℕ) [Fact p.Prime] :
    CyclotomicField p ℚ →ₐ[ℚ] CyclotomicField p ℚ :=
  ((cycloZetaK_spec p).powerBasis ℚ).lift (cycloZetaK p)⁻¹ (aeval_inv_minpoly p)

private lemma cycloConjHom_zetaK (p : ℕ) [Fact p.Prime] :
    cycloConjHom p (cycloZetaK p) = (cycloZetaK p)⁻¹ := by
  unfold cycloConjHom
  have hgen := ((cycloZetaK_spec p).powerBasis ℚ).lift_gen (cycloZetaK p)⁻¹ (aeval_inv_minpoly p)
  rwa [(cycloZetaK_spec p).powerBasis_gen ℚ] at hgen

private noncomputable def cycloConjK (p : ℕ) [Fact p.Prime] :
    CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ :=
  AlgEquiv.ofAlgHom (cycloConjHom p) (cycloConjHom p)
    (((cycloZetaK_spec p).powerBasis ℚ).algHom_ext (by
      rw [(cycloZetaK_spec p).powerBasis_gen ℚ, AlgHom.comp_apply, cycloConjHom_zetaK,
        map_inv₀, cycloConjHom_zetaK, inv_inv, AlgHom.id_apply]))
    (((cycloZetaK_spec p).powerBasis ℚ).algHom_ext (by
      rw [(cycloZetaK_spec p).powerBasis_gen ℚ, AlgHom.comp_apply, cycloConjHom_zetaK,
        map_inv₀, cycloConjHom_zetaK, inv_inv, AlgHom.id_apply]))

private lemma cycloConjK_zetaK (p : ℕ) [Fact p.Prime] :
    cycloConjK p (cycloZetaK p) = (cycloZetaK p)⁻¹ :=
  cycloConjHom_zetaK p

private noncomputable def cycloConjInt (p : ℕ) [Fact p.Prime] :
    𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ) :=
  (RingOfIntegers.mapAlgEquiv (cycloConjK p)).toRingEquiv

private lemma coe_cycloConjInt (p : ℕ) [Fact p.Prime] (x : 𝓞 (CyclotomicField p ℚ)) :
    algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) (cycloConjInt p x) =
      cycloConjK p (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) x) := by
  unfold cycloConjInt
  rfl

private lemma map_cycloConjK_eq_star (p : ℕ) [hp : Fact p.Prime]
    (ψ : CyclotomicField p ℚ →+* ℂ) (x : CyclotomicField p ℚ) :
    ψ (cycloConjK p x) = starRingEnd ℂ (ψ x) := by
  let f₁ : CyclotomicField p ℚ →ₐ[ℚ] ℂ := (ψ.comp (cycloConjK p).toRingHom).toRatAlgHom
  let f₂ : CyclotomicField p ℚ →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp ψ).toRatAlgHom
  have hpow : (ψ (cycloZetaK p)) ^ p = 1 := by
    rw [← map_pow, (cycloZetaK_spec p).pow_eq_one, map_one]
  have hnorm_pow : ‖ψ (cycloZetaK p)‖ ^ p = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖ψ (cycloZetaK p)‖ = 1 := by
    have h1 : (1 : ℝ) ^ p = 1 := one_pow p
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.out.ne_zero).mp (hnorm_pow.trans h1.symm)
  have hstar_zeta : starRingEnd ℂ (ψ (cycloZetaK p)) = (ψ (cycloZetaK p))⁻¹ := by
    have hmul : ψ (cycloZetaK p) * starRingEnd ℂ (ψ (cycloZetaK p)) = 1 := by
      rw [mul_comm, Complex.normSq_eq_conj_mul_self.symm, Complex.normSq_eq_norm_sq, hnorm,
        one_pow, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have heq : f₁ = f₂ := ((cycloZetaK_spec p).powerBasis ℚ).algHom_ext (by
    rw [(cycloZetaK_spec p).powerBasis_gen ℚ]
    change ψ (cycloConjK p (cycloZetaK p)) = starRingEnd ℂ (ψ (cycloZetaK p))
    rw [cycloConjK_zetaK, map_inv₀, hstar_zeta])
  exact AlgHom.congr_fun heq x

private lemma prime_natCast_eq_unit_mul_pow (p : ℕ) [hp : Fact p.Prime] :
    ∃ u : 𝓞 (CyclotomicField p ℚ), IsUnit u ∧
      (p : 𝓞 (CyclotomicField p ℚ)) = u * (cycloZetaInt p - 1) ^ (p - 1) := by
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hζ' : IsPrimitiveRoot (cycloZetaInt p) ((p - 1) + 1) := by
    rw [hp1]; exact cycloZetaInt_spec p
  have hprod := hζ'.prod_one_sub_pow_eq_order
  have hcast : ((p - 1 : ℕ) : 𝓞 (CyclotomicField p ℚ)) + 1 = (p : 𝓞 (CyclotomicField p ℚ)) := by
    exact_mod_cast hp1
  rw [hcast] at hprod
  have hunit_each : ∀ k : ℕ,
      ∃ u : 𝓞 (CyclotomicField p ℚ), IsUnit u ∧
        (k ∈ Finset.range (p - 1) →
          1 - cycloZetaInt p ^ (k + 1) = u * (cycloZetaInt p - 1)) := by
    intro k
    by_cases hk : k ∈ Finset.range (p - 1)
    · have hk_lt : k + 1 < p := by rw [Finset.mem_range] at hk; omega
      have hdvd1 : cycloZetaInt p - 1 ∣ 1 - cycloZetaInt p ^ (k + 1) := by
        obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (cycloZetaInt p) 1 (k + 1)
        exact ⟨-q, by rw [one_pow] at hq; linear_combination -hq⟩
      let j : ZMod p := (k + 1 : ℕ)
      have hj_ne : j ≠ 0 := by
        intro hj0
        have hdvd_p : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp hj0
        exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos k) hdvd_p) hk_lt
      let m : ℕ := j⁻¹.val
      have hjm : (k + 1) * m % p = 1 % p := by
        have h1 : ((k + 1 : ℕ) : ZMod p) * (m : ZMod p) = 1 := by
          simpa [j, m, ZMod.natCast_zmod_val] using ZMod.mul_inv_of_unit j (IsUnit.mk0 j hj_ne)
        have h2 : (((k + 1) * m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [Nat.cast_mul, Nat.cast_one]; exact h1
        exact (ZMod.natCast_eq_natCast_iff' ((k + 1) * m) 1 p).mp h2
      have hpow_m : (cycloZetaInt p ^ (k + 1)) ^ m = cycloZetaInt p := by
        rw [← pow_mul, ← Nat.mod_add_div ((k + 1) * m) p, pow_add, pow_mul,
          (cycloZetaInt_spec p).pow_eq_one, one_pow, mul_one, hjm,
          Nat.mod_eq_of_lt hp.out.one_lt, pow_one]
      have hdvd2 : 1 - cycloZetaInt p ^ (k + 1) ∣ cycloZetaInt p - 1 := by
        obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (cycloZetaInt p ^ (k + 1)) 1 m
        refine ⟨-r, ?_⟩
        rw [one_pow, hpow_m] at hr
        linear_combination hr
      obtain ⟨c, hc⟩ := hdvd1
      obtain ⟨d, hd⟩ := hdvd2
      have hcd : c * d = 1 := mul_left_cancel₀ (prime_cycloZetaInt_sub_one p).ne_zero (by
        calc
          (cycloZetaInt p - 1) * (c * d) = (cycloZetaInt p - 1) * c * d := by ring
          _ = (1 - cycloZetaInt p ^ (k + 1)) * d := by rw [← hc]
          _ = (cycloZetaInt p - 1) * 1 := by rw [← hd, mul_one])
      exact ⟨c, IsUnit.of_mul_eq_one d hcd, fun _ ↦ by rw [hc, mul_comm]⟩
    · exact ⟨1, isUnit_one, fun hmem ↦ False.elim (hk hmem)⟩
  choose uFn huFn hEqFn using hunit_each
  refine ⟨∏ k ∈ Finset.range (p - 1), uFn k,
    Finset.prod_induction uFn IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun k _ ↦ huFn k, ?_⟩
  rw [← hprod, Finset.prod_congr rfl fun k hk ↦ hEqFn k hk, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]

private lemma cycloConjInt_zetaInt_sub_one (p : ℕ) [hp : Fact p.Prime] :
    ∃ u : 𝓞 (CyclotomicField p ℚ), IsUnit u ∧
      cycloConjInt p (cycloZetaInt p - 1) = u * (cycloZetaInt p - 1) := by
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hmul_zeta : cycloZetaInt p ^ (p - 1) * cycloZetaInt p = 1 := by
    rw [← pow_succ, hp1, (cycloZetaInt_spec p).pow_eq_one]
  have hu_inv : IsUnit (cycloZetaInt p ^ (p - 1)) :=
    IsUnit.of_mul_eq_one _ hmul_zeta
  refine ⟨-(cycloZetaInt p ^ (p - 1)), hu_inv.neg, ?_⟩
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, coe_cycloConjInt,
    map_sub, map_one, map_sub, map_one]
  have hinvK : (cycloZetaK p)⁻¹ =
      algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) (cycloZetaInt p ^ (p - 1)) := by
    refine inv_eq_of_mul_eq_one_left ?_
    have hK := congrArg (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) hmul_zeta
    rwa [map_mul, ← RingOfIntegers.coe_eq_algebraMap (cycloZetaInt p), coe_cycloZetaInt,
      map_one] at hK
  rw [← RingOfIntegers.coe_eq_algebraMap (cycloZetaInt p), coe_cycloZetaInt, cycloConjK_zetaK,
    hinvK, map_mul, map_neg, map_sub, map_one,
    ← RingOfIntegers.coe_eq_algebraMap (cycloZetaInt p), coe_cycloZetaInt]
  have hK := congrArg (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) hmul_zeta
  rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap (cycloZetaInt p), coe_cycloZetaInt,
    map_one] at hK
  linear_combination hK

private lemma cycloEmbedC_int_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective
      ((cycloEmbedC p).comp (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))) :=
  (cycloEmbedC p).injective.comp RingOfIntegers.coe_injective

private lemma mul_cycloConjInt_eq_of_norm_sq (p : ℕ) [Fact p.Prime]
    (α : 𝓞 (CyclotomicField p ℚ)) {m : ℕ}
    (hnorm : ‖cycloEmbedC p (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α)‖ ^ 2 =
      (p : ℝ) ^ m) :
    α * cycloConjInt p α = (p : 𝓞 (CyclotomicField p ℚ)) ^ m := by
  apply cycloEmbedC_int_injective p
  simp only [RingHom.comp_apply, map_mul, coe_cycloConjInt, map_cycloConjK_eq_star,
    map_pow, map_natCast]
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
  push_cast
  rfl

private noncomputable def cycloGaussSumInt (p : ℕ) [Fact p.Prime] : 𝓞 (CyclotomicField p ℚ) :=
  ∑ j : ZMod p, (quadraticChar (ZMod p) j : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ j.val

private lemma cycloEmbedC_gaussSumInt (p : ℕ) [Fact p.Prime] :
    cycloEmbedC p
        (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) (cycloGaussSumInt p)) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  unfold cycloGaussSumInt
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_intCast, map_intCast, cycloEmbedC_zetaInt_pow]
  rfl

private lemma gaussSum_quadraticChar_sq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar ^ 2 =
      (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hχ₁ : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    rw [MulChar.ringHomComp_ne_one_iff Int.cast_injective]
    exact quadraticChar_ne_one hchar
  have hχ₂ : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic := by
    rw [MulChar.isQuadratic_iff_sq_eq_one, MulChar.ringHomComp_pow,
      MulChar.isQuadratic_iff_sq_eq_one.mp (quadraticChar_isQuadratic (F := ZMod p)),
      MulChar.ringHomComp_one]
  have hsq := gaussSum_sq hχ₁ hχ₂ (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at hsq
  exact hsq

private lemma cycloGaussSumInt_mul_conj {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    cycloGaussSumInt p * cycloConjInt p (cycloGaussSumInt p) = (p : 𝓞 (CyclotomicField p ℚ)) := by
  have hnorm_sq :
      ‖cycloEmbedC p
          (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
            (cycloGaussSumInt p))‖ ^ 2 = (p : ℝ) ^ 1 := by
    rw [cycloEmbedC_gaussSumInt, ← norm_pow, gaussSum_quadraticChar_sq hp2, norm_mul]
    have hneg1 : (-1 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]; exact one_ne_zero
    have hpm : quadraticChar (ZMod p) (-1) = 1 ∨ quadraticChar (ZMod p) (-1) = -1 :=
      quadraticChar_dichotomy hneg1
    have hnorm1 : ‖(quadraticChar (ZMod p) (-1) : ℂ)‖ = 1 := by
      rcases hpm with h1 | h1 <;> simp [h1]
    rw [hnorm1, one_mul, Complex.norm_natCast, pow_one]
  simpa using mul_cycloConjInt_eq_of_norm_sq p (cycloGaussSumInt p) hnorm_sq

private lemma cycloGaussSumInt_eq_unit_mul_pow {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ v : 𝓞 (CyclotomicField p ℚ), IsUnit v ∧
      cycloGaussSumInt p = v * (cycloZetaInt p - 1) ^ ((p - 1) / 2) := by
  obtain ⟨u_p, hu_p, hp_eq⟩ := prime_natCast_eq_unit_mul_pow p
  obtain ⟨u_c, hu_c, hc_eq⟩ := cycloConjInt_zetaInt_sub_one p
  have hmul := cycloGaussSumInt_mul_conj hp2
  rw [hp_eq] at hmul
  obtain ⟨v, b, hv, _, hb_eq⟩ :=
    exists_isUnit_mul_pow_of_mul_eq_unit_mul_pow (prime_cycloZetaInt_sub_one p) (p - 1) hu_p hmul
  have hconj_v : IsUnit (cycloConjInt p v) := hv.map (cycloConjInt p).toRingHom
  have hconj_eq : cycloConjInt p (cycloGaussSumInt p) =
      (cycloConjInt p v * u_c ^ b) * (cycloZetaInt p - 1) ^ b := by
    rw [hb_eq, map_mul, map_pow, hc_eq, mul_pow]; ring
  have hprod_eq : (v * (cycloConjInt p v * u_c ^ b)) * (cycloZetaInt p - 1) ^ (2 * b) =
      u_p * (cycloZetaInt p - 1) ^ (p - 1) := by
    calc
      (v * (cycloConjInt p v * u_c ^ b)) * (cycloZetaInt p - 1) ^ (2 * b) =
          (v * (cycloZetaInt p - 1) ^ b) *
            ((cycloConjInt p v * u_c ^ b) * (cycloZetaInt p - 1) ^ b) := by
        rw [two_mul, pow_add]; ring
      _ = cycloGaussSumInt p * cycloConjInt p (cycloGaussSumInt p) := by rw [← hb_eq, ← hconj_eq]
      _ = u_p * (cycloZetaInt p - 1) ^ (p - 1) := hmul
  have h2b : 2 * b = p - 1 := eq_of_unit_mul_pow_eq_unit_mul_pow (prime_cycloZetaInt_sub_one p)
    (hv.mul (hconj_v.mul (hu_c.pow b))) hu_p hprod_eq
  have hb_val : b = (p - 1) / 2 := by omega
  exact ⟨v, hv, hb_val ▸ hb_eq⟩

private lemma unit_eq_pm_zeta_pow_of_mul_conj_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (w : (𝓞 (CyclotomicField p ℚ))ˣ)
    (hw : (w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w = 1) :
    ∃ (ε : ℤ) (r : ZMod p), (ε = 1 ∨ ε = -1) ∧
      (w : 𝓞 (CyclotomicField p ℚ)) = (ε : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ r.val := by
  have hwK : algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) w *
      cycloConjK p (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) w) = 1 := by
    have h := congrArg (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) hw
    rwa [map_mul, coe_cycloConjInt, map_one] at h
  have hnorm_all : ∀ ψ : CyclotomicField p ℚ →+* ℂ,
      ‖ψ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) w)‖ = 1 := by
    intro ψ
    have hψ := congrArg ψ hwK
    rw [map_mul, map_one, map_cycloConjK_eq_star, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq] at hψ
    have hsq : ‖ψ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) w)‖ ^ 2 = 1 := by
      exact_mod_cast hψ
    have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (hsq.trans h1.symm)
  have htor : w ∈ NumberField.Units.torsion (CyclotomicField p ℚ) := by
    rw [NumberField.Units.mem_torsion, NumberField.InfinitePlace.eq_iff_eq]
    exact hnorm_all
  have hpow2p : w ^ (2 * p) = 1 := by
    have hord := NumberField.Units.pow_torsionOrder_eq_one (CyclotomicField p ℚ) htor
    have hodd : ¬ Even p := by
      rw [Nat.not_even_iff_odd]
      exact hp.out.odd_of_ne_two (by omega)
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p),
      ite_eq_right_iff.mpr fun hev ↦ False.elim (hodd hev)] at hord
    exact hord
  have hval2p : (w : 𝓞 (CyclotomicField p ℚ)) ^ (2 * p) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow2p, Units.val_one]
  have hsq : ((w : 𝓞 (CyclotomicField p ℚ)) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hval2p]
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  rcases sq_eq_one_iff.mp hsq with hwp1 | hwp_neg1
  · have hwK_p : (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) w) ^ p = 1 := by
      rw [← map_pow, hwp1, map_one]
    obtain ⟨i, hi, hi_eq⟩ := (cycloZetaK_spec p).eq_pow_of_pow_eq_one hwK_p
    refine ⟨1, (i : ZMod p), Or.inl rfl, ?_⟩
    have hval_i : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
    rw [Int.cast_one, one_mul, hval_i]
    apply RingOfIntegers.coe_injective
    rw [map_pow, ← RingOfIntegers.coe_eq_algebraMap (cycloZetaInt p), coe_cycloZetaInt, hi_eq]
  · have hneg_p : (-(w : 𝓞 (CyclotomicField p ℚ))) ^ p = 1 := by
      rw [neg_pow, hp_odd.neg_one_pow, hwp_neg1]; ring
    have hwK_p : (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
        (-(w : 𝓞 (CyclotomicField p ℚ)))) ^ p = 1 := by
      rw [← map_pow, hneg_p, map_one]
    obtain ⟨i, hi, hi_eq⟩ := (cycloZetaK_spec p).eq_pow_of_pow_eq_one hwK_p
    refine ⟨-1, (i : ZMod p), Or.inr rfl, ?_⟩
    have hval_i : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, hval_i]
    have hneg_eq : -(w : 𝓞 (CyclotomicField p ℚ)) = cycloZetaInt p ^ i := by
      apply RingOfIntegers.coe_injective
      rw [map_pow, ← RingOfIntegers.coe_eq_algebraMap (cycloZetaInt p), coe_cycloZetaInt, hi_eq]
    linear_combination -hneg_eq

private lemma cycloInt_eq_of_norm_sq_eq_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (α : 𝓞 (CyclotomicField p ℚ)) (m : ℕ)
    (hnorm : ‖cycloEmbedC p (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α)‖ ^ 2 =
      (p : ℝ) ^ m) :
    (Even m ∧ ∃ (ε : ℤ) (r : ZMod p), (ε = 1 ∨ ε = -1) ∧
      α = (ε : 𝓞 (CyclotomicField p ℚ)) * (p : 𝓞 (CyclotomicField p ℚ)) ^ (m / 2) *
        cycloZetaInt p ^ r.val) ∨
    (Odd m ∧ ∃ (ε : ℤ) (r : ZMod p), (ε = 1 ∨ ε = -1) ∧
      α = (ε : 𝓞 (CyclotomicField p ℚ)) * (p : 𝓞 (CyclotomicField p ℚ)) ^ ((m - 1) / 2) *
        cycloGaussSumInt p * cycloZetaInt p ^ r.val) := by
  obtain ⟨u_p, hu_p, hp_eq⟩ := prime_natCast_eq_unit_mul_pow p
  obtain ⟨u_c, hu_c, hc_eq⟩ := cycloConjInt_zetaInt_sub_one p
  have hmul : α * cycloConjInt p α = (p : 𝓞 (CyclotomicField p ℚ)) ^ m :=
    mul_cycloConjInt_eq_of_norm_sq p α hnorm
  have hpm_eq : (p : 𝓞 (CyclotomicField p ℚ)) ^ m =
      u_p ^ m * (cycloZetaInt p - 1) ^ (m * (p - 1)) := by
    rw [hp_eq, mul_pow, ← pow_mul, mul_comm (p - 1) m]
  have hmul' : α * cycloConjInt p α = u_p ^ m * (cycloZetaInt p - 1) ^ (m * (p - 1)) :=
    hmul.trans hpm_eq
  obtain ⟨v, a, hv, _, ha_eq⟩ := exists_isUnit_mul_pow_of_mul_eq_unit_mul_pow
    (prime_cycloZetaInt_sub_one p) (m * (p - 1)) (hu_p.pow m) hmul'
  have hconj_v : IsUnit (cycloConjInt p v) := hv.map (cycloConjInt p).toRingHom
  have hconj_eq : cycloConjInt p α =
      (cycloConjInt p v * u_c ^ a) * (cycloZetaInt p - 1) ^ a := by
    rw [ha_eq, map_mul, map_pow, hc_eq, mul_pow]; ring
  have hprod_eq : (v * (cycloConjInt p v * u_c ^ a)) * (cycloZetaInt p - 1) ^ (2 * a) =
      u_p ^ m * (cycloZetaInt p - 1) ^ (m * (p - 1)) := by
    calc
      (v * (cycloConjInt p v * u_c ^ a)) * (cycloZetaInt p - 1) ^ (2 * a) =
          (v * (cycloZetaInt p - 1) ^ a) *
            ((cycloConjInt p v * u_c ^ a) * (cycloZetaInt p - 1) ^ a) := by
        rw [two_mul, pow_add]; ring
      _ = α * cycloConjInt p α := by rw [← ha_eq, ← hconj_eq]
      _ = u_p ^ m * (cycloZetaInt p - 1) ^ (m * (p - 1)) := hmul'
  have h2a : 2 * a = m * (p - 1) := eq_of_unit_mul_pow_eq_unit_mul_pow
    (prime_cycloZetaInt_sub_one p) (hv.mul (hconj_v.mul (hu_c.pow a))) (hu_p.pow m) hprod_eq
  have hp_ne_zero : (p : 𝓞 (CyclotomicField p ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · left
    refine ⟨hm_even, ?_⟩
    obtain ⟨k, hk⟩ := hm_even
    have hk_div : m / 2 = k := by omega
    have h2a' : 2 * a = 2 * (k * (p - 1)) := by rw [h2a, hk]; ring
    have ha_val : a = k * (p - 1) := by omega
    let w : (𝓞 (CyclotomicField p ℚ))ˣ := hv.unit * (hu_p.unit ^ k)⁻¹
    have hα_w : α = (w : 𝓞 (CyclotomicField p ℚ)) * (p : 𝓞 (CyclotomicField p ℚ)) ^ k := by
      have hu_inv : (((hu_p.unit ^ k)⁻¹ : (𝓞 (CyclotomicField p ℚ))ˣ) :
          𝓞 (CyclotomicField p ℚ)) * u_p ^ k = 1 := by
        simpa [Units.val_pow_eq_pow_val, IsUnit.unit_spec] using (hu_p.unit ^ k).inv_mul
      calc
        α = v * (cycloZetaInt p - 1) ^ (k * (p - 1)) := ha_val ▸ ha_eq
        _ = v * ((((hu_p.unit ^ k)⁻¹ : (𝓞 (CyclotomicField p ℚ))ˣ) :
              𝓞 (CyclotomicField p ℚ)) * u_p ^ k) *
              (cycloZetaInt p - 1) ^ (k * (p - 1)) := by rw [hu_inv, mul_one]
        _ = (w : 𝓞 (CyclotomicField p ℚ)) *
              (u_p ^ k * (cycloZetaInt p - 1) ^ (k * (p - 1))) := by
          simp only [w, Units.val_mul, IsUnit.unit_spec]; ring
        _ = (w : 𝓞 (CyclotomicField p ℚ)) * (p : 𝓞 (CyclotomicField p ℚ)) ^ k := by
          rw [hp_eq, mul_pow, ← pow_mul, mul_comm (p - 1) k]
    have hw_conj : (w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w = 1 := by
      have hm2k : m = 2 * k := by omega
      have hmul_w : ((w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w) *
          (p : 𝓞 (CyclotomicField p ℚ)) ^ m = 1 * (p : 𝓞 (CyclotomicField p ℚ)) ^ m := by
        calc
          ((w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w) *
              (p : 𝓞 (CyclotomicField p ℚ)) ^ m =
              ((w : 𝓞 (CyclotomicField p ℚ)) * (p : 𝓞 (CyclotomicField p ℚ)) ^ k) *
                cycloConjInt p ((w : 𝓞 (CyclotomicField p ℚ)) *
                  (p : 𝓞 (CyclotomicField p ℚ)) ^ k) := by
            rw [map_mul, map_pow, map_natCast, hm2k, two_mul, pow_add]; ring
          _ = α * cycloConjInt p α := by rw [← hα_w]
          _ = 1 * (p : 𝓞 (CyclotomicField p ℚ)) ^ m := by rw [hmul, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero m hp_ne_zero) hmul_w
    obtain ⟨ε, r, hε, hw_eq⟩ := unit_eq_pm_zeta_pow_of_mul_conj_eq_one hp2 w hw_conj
    exact ⟨ε, r, hε, by rw [hk_div, hα_w, hw_eq]; ring⟩
  · right
    refine ⟨hm_odd, ?_⟩
    obtain ⟨k, hk⟩ := hm_odd
    have hk_div : (m - 1) / 2 = k := by omega
    obtain ⟨v_G, hv_G, hG_eq⟩ := cycloGaussSumInt_eq_unit_mul_pow hp2
    have hp_even : p - 1 = 2 * ((p - 1) / 2) := by
      have hp_odd' : Odd p := hp.out.odd_of_ne_two (by omega)
      obtain ⟨q, hq⟩ := hp_odd'
      omega
    have h2a' : 2 * a = 2 * (k * (p - 1) + (p - 1) / 2) := by
      calc
        2 * a = (2 * k + 1) * (p - 1) := by rw [h2a, hk]
        _ = 2 * k * (p - 1) + (p - 1) := by ring
        _ = 2 * k * (p - 1) + 2 * ((p - 1) / 2) := by rw [← hp_even]
        _ = 2 * (k * (p - 1) + (p - 1) / 2) := by ring
    have ha_val : a = k * (p - 1) + (p - 1) / 2 := by omega
    let u_β : (𝓞 (CyclotomicField p ℚ))ˣ := hu_p.unit ^ k * hv_G.unit
    let w : (𝓞 (CyclotomicField p ℚ))ˣ := hv.unit * u_β⁻¹
    have hα_w : α = (w : 𝓞 (CyclotomicField p ℚ)) *
        ((p : 𝓞 (CyclotomicField p ℚ)) ^ k * cycloGaussSumInt p) := by
      have hu_inv : ((u_β⁻¹ : (𝓞 (CyclotomicField p ℚ))ˣ) : 𝓞 (CyclotomicField p ℚ)) *
          (u_p ^ k * v_G) = 1 := by
        simpa [u_β, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using u_β.inv_mul
      calc
        α = v * (cycloZetaInt p - 1) ^ (k * (p - 1) + (p - 1) / 2) := ha_val ▸ ha_eq
        _ = v * (((u_β⁻¹ : (𝓞 (CyclotomicField p ℚ))ˣ) : 𝓞 (CyclotomicField p ℚ)) *
              (u_p ^ k * v_G)) * (cycloZetaInt p - 1) ^ (k * (p - 1) + (p - 1) / 2) := by
          rw [hu_inv, mul_one]
        _ = (w : 𝓞 (CyclotomicField p ℚ)) *
              ((u_p ^ k * (cycloZetaInt p - 1) ^ (k * (p - 1))) *
                (v_G * (cycloZetaInt p - 1) ^ ((p - 1) / 2))) := by
          simp only [w, Units.val_mul, IsUnit.unit_spec]; rw [pow_add]; ring
        _ = (w : 𝓞 (CyclotomicField p ℚ)) *
              ((p : 𝓞 (CyclotomicField p ℚ)) ^ k * cycloGaussSumInt p) := by
          rw [← hG_eq, hp_eq, mul_pow, ← pow_mul, mul_comm (p - 1) k]
    have hw_conj : (w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w = 1 := by
      have hG_conj := cycloGaussSumInt_mul_conj hp2
      have hmul_w : ((w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w) *
          (p : 𝓞 (CyclotomicField p ℚ)) ^ m = 1 * (p : 𝓞 (CyclotomicField p ℚ)) ^ m := by
        calc
          ((w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w) *
              (p : 𝓞 (CyclotomicField p ℚ)) ^ m =
              ((w : 𝓞 (CyclotomicField p ℚ)) * cycloConjInt p w) *
                ((p : 𝓞 (CyclotomicField p ℚ)) ^ (2 * k) *
                  (cycloGaussSumInt p * cycloConjInt p (cycloGaussSumInt p))) := by
            rw [hG_conj, hk, pow_add, pow_one]
          _ = ((w : 𝓞 (CyclotomicField p ℚ)) *
                ((p : 𝓞 (CyclotomicField p ℚ)) ^ k * cycloGaussSumInt p)) *
              cycloConjInt p ((w : 𝓞 (CyclotomicField p ℚ)) *
                ((p : 𝓞 (CyclotomicField p ℚ)) ^ k * cycloGaussSumInt p)) := by
            rw [map_mul, map_mul, map_pow, map_natCast, two_mul, pow_add]; ring
          _ = α * cycloConjInt p α := by rw [← hα_w]
          _ = 1 * (p : 𝓞 (CyclotomicField p ℚ)) ^ m := by rw [hmul, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero m hp_ne_zero) hmul_w
    obtain ⟨ε, r, hε, hw_eq⟩ := unit_eq_pm_zeta_pow_of_mul_conj_eq_one hp2 w hw_conj
    exact ⟨ε, r, hε, by rw [hk_div, hα_w, hw_eq]; ring⟩

end CyclotomicNormClassification

/-! ### Hyun–Lee–Lee Walsh Spectrum Structure in Odd Characteristic -/

section HyunLeeLeeSpectrum

attribute [local instance] neZero_of_fact_prime

/-- Walsh-value structure theorem in odd characteristic: for any $t$-plateaued scalar function
$f : V \to \mathbb{F}_p$ on an $n$-dimensional $\mathbb{F}_p$-space $V$ ($|V| = p^n$, $p > 2$),
every nonzero Walsh coefficient $W_f(a)$ has the form $\pm p^{(n+t)/2} \zeta_p^r$ when $n + t$ is
even, and $\pm p^{(n+t-1)/2} G_p \zeta_p^r$ when $n + t$ is odd, where $G_p$ is the quadratic
Gauss sum over $\mathbb{F}_p$. -/
theorem scalarWalshTransform_eq_of_isTPlateauedScalar_odd {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {n t : ℕ} (hcard : Fintype.card V = p ^ n)
    {f : V → ZMod p} (hf : IsTPlateauedScalar (p := p) BV t f) {a : V}
    (ha : scalarWalshTransform (p := p) BV f a ≠ 0) :
    (Even (n + t) ∧ ∃ (ε : ℤ) (r : ZMod p), (ε = 1 ∨ ε = -1) ∧
      scalarWalshTransform (p := p) BV f a =
        (ε : ℂ) * (p : ℂ) ^ ((n + t) / 2) * ZMod.stdAddChar r) ∨
    (Odd (n + t) ∧ ∃ (ε : ℤ) (r : ZMod p), (ε = 1 ∨ ε = -1) ∧
      scalarWalshTransform (p := p) BV f a =
        (ε : ℂ) * (p : ℂ) ^ ((n + t - 1) / 2) *
          gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar *
          ZMod.stdAddChar r) := by
  let α : 𝓞 (CyclotomicField p ℚ) := ∑ x : V, cycloZetaInt p ^ (f x - BV a x).val
  have hα_embed : cycloEmbedC p
      (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α) =
      scalarWalshTransform (p := p) BV f a := by
    rw [scalarWalshTransform_def, map_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ cycloEmbedC_zetaInt_pow p (f x - BV a x)
  have hnorm : ‖cycloEmbedC p
      (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α)‖ ^ 2 =
      (p : ℝ) ^ (n + t) := by
    rw [hα_embed]
    rcases (isTPlateauedScalar_iff BV t f).mp hf a with h0 | hamp
    · exact False.elim (ha (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
    · rw [hamp, hcard, Nat.cast_pow, pow_add]
  rcases cycloInt_eq_of_norm_sq_eq_pow hp2 α (n + t) hnorm with
    ⟨heven, ε, r, hε, hα⟩ | ⟨hodd, ε, r, hε, hα⟩
  · left
    refine ⟨heven, ε, r, hε, ?_⟩
    rw [← hα_embed, hα]
    simp only [map_mul, cycloEmbedC_zetaInt_pow]
    simp only [map_intCast, map_pow, map_natCast]
  · right
    refine ⟨hodd, ε, r, hε, ?_⟩
    rw [← hα_embed, hα]
    simp only [map_mul, cycloEmbedC_gaussSumInt, cycloEmbedC_zetaInt_pow]
    simp only [map_intCast, map_pow, map_natCast]

/-- Complex amplitude-phase form of the Walsh-value structure theorem in odd characteristic: for a
$t$-plateaued function $f : V \to \mathbb{F}_p$ ($|V| = p^n$, $p > 2$), every nonzero Walsh
coefficient $W_f(a)$ equals $\varepsilon p^{(n+t)/2} \zeta_p^r$ with $\varepsilon \in \{1, -1\}$
when $n + t$ is even or $p \equiv 1 \pmod 4$, and $\varepsilon \in \{i, -i\}$ when $n + t$ is odd
and $p \equiv 3 \pmod 4$. -/
theorem scalarWalshTransform_eq_rpow_of_isTPlateauedScalar_odd {p : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {n t : ℕ} (hcard : Fintype.card V = p ^ n)
    {f : V → ZMod p} (hf : IsTPlateauedScalar (p := p) BV t f) {a : V}
    (ha : scalarWalshTransform (p := p) BV f a ≠ 0) :
    ((Even (n + t) ∨ p % 4 = 1) ∧ ∃ (ε : ℂ) (r : ZMod p), (ε = 1 ∨ ε = -1) ∧
      scalarWalshTransform (p := p) BV f a =
        ε * (((p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2) : ℝ) : ℂ) * ZMod.stdAddChar r) ∨
    ((Odd (n + t) ∧ p % 4 = 3) ∧ ∃ (ε : ℂ) (r : ZMod p), (ε = Complex.I ∨ ε = -Complex.I) ∧
      scalarWalshTransform (p := p) BV f a =
        ε * (((p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2) : ℝ) : ℂ) * ZMod.stdAddChar r) := by
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rcases scalarWalshTransform_eq_of_isTPlateauedScalar_odd hp2 BV hcard hf ha with
    ⟨heven, ε, r, hε, hW⟩ | ⟨hodd, ε, r, hε, hW⟩
  · left
    refine ⟨Or.inl heven, (ε : ℂ), r, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> simp
    · obtain ⟨k, hk⟩ := heven
      have hk_div : (n + t) / 2 = k := by omega
      have hrpow : (p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2) = (p : ℝ) ^ k := by
        rw [hk, show ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hW, hk_div, hrpow]
      push_cast
      rfl
  · obtain ⟨k, hk⟩ := hodd
    have hk_div : (n + t - 1) / 2 = k := by omega
    have hrpow : (p : ℝ) ^ (((n + t : ℕ) : ℝ) / 2) = (p : ℝ) ^ k * Real.sqrt p := by
      rw [hk, show ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
        Real.rpow_add hp_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hneg1 := quadraticChar_neg_one (F := ZMod p) hchar
    rw [ZMod.card, ZMod.χ₄_nat_mod_four] at hneg1
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have hp_odd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
      omega
    have hg_sq := gaussSum_quadraticChar_sq hp2
    rcases hmod4 with h1 | h3
    · left
      rw [h1] at hneg1
      have hχ4 : ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 := by decide
      rw [hneg1, hχ4, Int.cast_one, one_mul] at hg_sq
      have hsqrt_sq : (((Real.sqrt p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
        norm_cast; exact Real.sq_sqrt hp_nonneg
      have hg_pm := sq_eq_sq_iff_eq_or_eq_neg.mp (hg_sq.trans hsqrt_sq.symm)
      rcases hg_pm with hg_pos | hg_neg
      · refine ⟨Or.inr h1, (ε : ℂ), r, by rcases hε with rfl | rfl <;> simp, ?_⟩
        rw [hW, hk_div, hg_pos, hrpow]; push_cast; ring
      · refine ⟨Or.inr h1, -(ε : ℂ), r,
          by rcases hε with rfl | rfl <;> simp [or_comm], ?_⟩
        rw [hW, hk_div, hg_neg, hrpow]; push_cast; ring
    · right
      rw [h3] at hneg1
      have hχ4 : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
      rw [hneg1, hχ4, Int.cast_neg, Int.cast_one, neg_one_mul] at hg_sq
      have hisqrt_sq : (Complex.I * ((Real.sqrt p : ℝ) : ℂ)) ^ 2 = -(p : ℂ) := by
        rw [mul_pow, Complex.I_sq, neg_one_mul]
        congr 1; norm_cast; exact Real.sq_sqrt hp_nonneg
      have hg_pm := sq_eq_sq_iff_eq_or_eq_neg.mp (hg_sq.trans hisqrt_sq.symm)
      rcases hg_pm with hg_pos | hg_neg
      · refine ⟨⟨⟨k, hk⟩, h3⟩, (ε : ℂ) * Complex.I, r,
          by rcases hε with rfl | rfl <;> simp, ?_⟩
        rw [hW, hk_div, hg_pos, hrpow]; push_cast; ring
      · refine ⟨⟨⟨k, hk⟩, h3⟩, -(ε : ℂ) * Complex.I, r,
          by rcases hε with rfl | rfl <;> simp [or_comm], ?_⟩
        rw [hW, hk_div, hg_neg, hrpow]; push_cast; ring

end HyunLeeLeeSpectrum

/-! ### Zero-Frequency $d$-to-$1$ Congruence and Integrality -/

section AppendixADToOneIntegrality

attribute [local instance] neZero_of_fact_prime isCycloExt_rat numberField_cyclo

private lemma one_eq_neg_sum_Ico_cycloZetaInt (p : ℕ) [hp : Fact p.Prime] :
    (1 : 𝓞 (CyclotomicField p ℚ)) = -∑ i ∈ Finset.Ico 1 p, cycloZetaInt p ^ i := by
  have hsum := (cycloZetaInt_spec p).geom_sum_eq_zero hp.out.one_lt
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos, pow_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma sum_Ico_cycloZetaInt_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {c : ℕ → ℤ}
    (h : ∑ i ∈ Finset.Ico 1 p, (c i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i = 0) :
    ∀ i ∈ Finset.Ico 1 p, c i = 0 := by
  let hpb := (cycloZetaK_spec p).integralPowerBasis
  have hdim : hpb.dim = p - 1 := by
    rw [(cycloZetaK_spec p).integralPowerBasis_dim, Nat.totient_prime hp.out]
  have hgen : hpb.gen = cycloZetaInt p := (cycloZetaK_spec p).integralPowerBasis_gen
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hIco : Finset.Ico 1 p = Finset.Ico 1 ((p - 1) + 1) := by rw [hp1]
  have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by rw [hp1]
  have htop : ∑ i ∈ Finset.Ico 1 p, (c i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i =
      (∑ i ∈ Finset.Ico 1 (p - 1), (c i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i) +
        (c (p - 1) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ (p - 1) := by
    rw [hIco, Finset.sum_Ico_succ_top (by omega)]
  have hzeta_last : cycloZetaInt p ^ (p - 1) =
      -(1 + ∑ i ∈ Finset.Ico 1 (p - 1), cycloZetaInt p ^ i) := by
    have hgeom := (cycloZetaInt_spec p).geom_sum_eq_zero hp.out.one_lt
    rw [hrange, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (show 0 < p - 1 by omega), pow_zero] at hgeom
    linear_combination hgeom
  let d : ℕ → ℤ := fun k ↦ if k = 0 then -c (p - 1) else c k - c (p - 1)
  have hd_range : ∑ k ∈ Finset.range (p - 1),
      (d k : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ k = 0 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < p - 1 by omega), pow_zero]
    have hd0 : d 0 = -c (p - 1) := rfl
    have hd_ico : ∑ i ∈ Finset.Ico 1 (p - 1),
        (d i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i =
        ∑ i ∈ Finset.Ico 1 (p - 1),
          ((c i : 𝓞 (CyclotomicField p ℚ)) - c (p - 1)) * cycloZetaInt p ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by rw [Finset.mem_Ico] at hi; omega
      simp [d, hi0]
    rw [hd0, hd_ico]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [htop, hzeta_last] at h
    push_cast
    linear_combination h
  have hbasis_zero : ∑ j : Fin hpb.dim, d j.val • hpb.basis j = 0 := by
    have hfin : ∑ j : Fin hpb.dim, d j.val • hpb.basis j =
        ∑ k ∈ Finset.range hpb.dim, (d k : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zsmul_eq_mul, hpb.coe_basis, hgen]
    rwa [hfin, hdim]
  have hlin := (Fintype.linearIndependent_iff.mp hpb.basis.linearIndependent) (fun j ↦ d j.val)
    hbasis_zero
  have hc_last : c (p - 1) = 0 := by
    have h0 := hlin ⟨0, by omega⟩
    simp only [d, ↓reduceIte, neg_eq_zero] at h0
    exact h0
  intro i hi
  rw [Finset.mem_Ico] at hi
  by_cases hi_last : i = p - 1
  · rwa [hi_last]
  · have hi_eq := hlin ⟨i, by omega⟩
    have hi0 : i ≠ 0 := by omega
    simp only [d, hi0, ↓reduceIte, hc_last, sub_zero] at hi_eq
    exact hi_eq

private lemma eq_of_sum_Ico_cycloZetaInt_eq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {c₁ c₂ : ℕ → ℤ}
    (h : ∑ i ∈ Finset.Ico 1 p, (c₁ i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i =
      ∑ i ∈ Finset.Ico 1 p, (c₂ i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i) :
    ∀ i ∈ Finset.Ico 1 p, c₁ i = c₂ i := by
  have hsub : ∑ i ∈ Finset.Ico 1 p,
      ((c₁ i - c₂ i : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i = 0 := by
    simp_rw [Int.cast_sub, sub_mul]
    rw [Finset.sum_sub_distrib, h, sub_self]
  intro i hi
  exact sub_eq_zero.mp (sum_Ico_cycloZetaInt_eq_zero hp2 hsub i hi)

private lemma exists_sum_Ico_cycloZetaInt {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (C : 𝓞 (CyclotomicField p ℚ)) :
    ∃ a : ℕ → ℤ, C = ∑ i ∈ Finset.Ico 1 p,
      (a i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
  let hpb := (cycloZetaK_spec p).integralPowerBasis
  have hdim : hpb.dim = p - 1 := by
    rw [(cycloZetaK_spec p).integralPowerBasis_dim, Nat.totient_prime hp.out]
  have hgen : hpb.gen = cycloZetaInt p := (cycloZetaK_spec p).integralPowerBasis_gen
  let b : ℕ → ℤ := fun k ↦ if hk : k < hpb.dim then hpb.basis.repr C ⟨k, hk⟩ else 0
  have hrepr : C = ∑ k ∈ Finset.range (p - 1),
      (b k : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ k := by
    conv_lhs => rw [← hpb.basis.sum_repr C]
    rw [← hdim, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, j.isLt, ↓reduceDIte, Fin.eta, zsmul_eq_mul, hpb.coe_basis, hgen]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < p - 1 by omega), pow_zero,
    one_eq_neg_sum_Ico_cycloZetaInt p] at hrepr
  have hpad : ∑ i ∈ Finset.Ico 1 (p - 1),
      (b i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i =
      ∑ i ∈ Finset.Ico 1 p,
        ((if i < p - 1 then b i else 0 : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
    have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
    have hIco : Finset.Ico 1 p = Finset.Ico 1 ((p - 1) + 1) := by rw [hp1]
    rw [hIco, Finset.sum_Ico_succ_top (by omega)]
    simp only [lt_self_iff_false, ↓reduceIte, Int.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < p - 1 := (Finset.mem_Ico.mp hi).2
    simp [hi_lt]
  refine ⟨fun i ↦ (if i < p - 1 then b i else 0) - b 0, ?_⟩
  rw [hrepr, hpad, mul_neg, Finset.mul_sum, ← neg_one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

private lemma int_not_unit_of_one_lt {d : ℕ} (hd : 1 < d) (c : ℤ) : (d : ℤ) * c ≠ 1 := by
  intro heq
  have habs := congrArg Int.natAbs heq
  rw [Int.natAbs_mul, Int.natAbs_natCast, show (1 : ℤ).natAbs = 1 from rfl] at habs
  have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right habs
  omega

private lemma sum_isDToOne_eq_one_add_mul {V : Type*} [Zero V] [Fintype V] [DecidableEq V]
    {d : ℕ} {F : V → V} (hdto1 : IsDToOne d F) (hd : 1 < d) (hF0 : F 0 = 0)
    (hpre0 : preimageCard F 0 = 1) {R : Type*} [CommRing R] (ψ : V → R) (hψ0 : ψ 0 = 1) :
    (∑ x : V, ψ (F x)) = 1 + (d : R) * ∑ β ∈ (imageFinset F).erase 0, ψ β := by
  have h0_mem : (0 : V) ∈ imageFinset F := (mem_imageFinset F 0).mpr ⟨0, hF0⟩
  rw [isDToOne_def] at hdto1
  obtain ⟨_, β₀, ⟨_, hrest⟩, _⟩ := hdto1
  have hβ₀_eq : β₀ = 0 := by
    by_contra hne
    rcases hrest 0 (Ne.symm hne) with h0 | hd_eq <;> omega
  subst hβ₀_eq
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imageFinset F) (g := F)
    (fun x _ ↦ (mem_imageFinset F (F x)).mpr ⟨x, rfl⟩) (fun x ↦ ψ (F x))).symm
  have hfib_simp : ∀ β ∈ imageFinset F,
      (∑ x ∈ Finset.univ.filter (fun x ↦ F x = β), ψ (F x)) =
        (preimageCard F β : R) * ψ β := by
    intro β _
    have hconst : ∀ x ∈ Finset.univ.filter (fun x ↦ F x = β), ψ (F x) = ψ β := fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, preimageCard_eq_card_filter]
  rw [hfib, Finset.sum_congr rfl hfib_simp,
    ← Finset.add_sum_erase (imageFinset F) (fun β ↦ (preimageCard F β : R) * ψ β) h0_mem,
    hpre0, Nat.cast_one, one_mul, hψ0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  obtain ⟨hβ_ne, hβ_im⟩ := Finset.mem_erase.mp hβ
  have hpos : 0 < preimageCard F β := (mem_imageFinset_iff_preimageCard_pos F β).mp hβ_im
  rcases hrest β hβ_ne with h0 | hd_eq
  · omega
  · rw [hd_eq]

private lemma cycloEmbedC_walshTransform_zero {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV BW : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (F : V → V) (b : V) :
    cycloEmbedC p (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
      (∑ x : V, cycloZetaInt p ^ (BW b (F x)).val)) =
      walshTransform (p := p) BV BW F b 0 := by
  rw [walshTransform_def]
  simp only [map_zero, LinearMap.zero_apply, sub_zero]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ cycloEmbedC_zetaInt_pow p (BW b (F x))

/-- Fiberwise decomposition of the zero-frequency Walsh coefficient of a $d$-to-$1$ map with
$F(0) = 0$ and $|F^{-1}(0)| = 1$: $W_F(b, 0) = 1 + d \sum_{\beta \in \mathrm{im}(F) \setminus
\{0\}} \zeta_p^{\langle b, \beta \rangle}$. -/
theorem walshTransform_zero_eq_one_add_mul_of_isDToOne {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV BW : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {d : ℕ} {F : V → V}
    (hdto1 : IsDToOne d F) (hd : 1 < d) (hF0 : F 0 = 0) (hpre0 : preimageCard F 0 = 1) (b : V) :
    walshTransform (p := p) BV BW F b 0 =
      1 + (d : ℂ) * ∑ β ∈ (imageFinset F).erase 0, ZMod.stdAddChar (BW b β) := by
  rw [walshTransform_def]
  simp only [map_zero, LinearMap.zero_apply, sub_zero]
  exact sum_isDToOne_eq_one_add_mul hdto1 hd hF0 hpre0 (fun β ↦ ZMod.stdAddChar (BW b β))
    (by rw [map_zero, AddChar.map_zero_eq_one])

/-- For a $d$-to-$1$ map with $d > 1$, $F(0) = 0$, and $|F^{-1}(0)| = 1$, every zero-frequency
Walsh coefficient $W_F(b, 0)$ is nonzero. -/
theorem walshTransform_zero_ne_zero_of_isDToOne {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV BW : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {d : ℕ} {F : V → V}
    (hdto1 : IsDToOne d F) (hd : 1 < d) (hF0 : F 0 = 0) (hpre0 : preimageCard F 0 = 1) (b : V) :
    walshTransform (p := p) BV BW F b 0 ≠ 0 := by
  have hp_cases : p = 2 ∨ 2 < p := by have := hp.out.two_le; omega
  rcases hp_cases with rfl | hp2
  · intro hzero
    rw [walshTransform_zero_eq_one_add_mul_of_isDToOne BV BW hdto1 hd hF0 hpre0 b] at hzero
    let c : ℤ := ∑ β ∈ (imageFinset F).erase 0, if BW b β = 0 then (1 : ℤ) else -1
    have hc : (∑ β ∈ (imageFinset F).erase 0, ZMod.stdAddChar (N := 2) (BW b β)) = (c : ℂ) := by
      simp only [c, Int.cast_sum]
      exact Finset.sum_congr rfl fun β _ ↦ stdAddChar_two_eq_int_cast (BW b β)
    rw [hc] at hzero
    have hz : (1 : ℤ) + (d : ℤ) * c = 0 := by exact_mod_cast hzero
    exact int_not_unit_of_one_lt hd (-c) (by linear_combination -hz)
  · intro hzero
    let α : 𝓞 (CyclotomicField p ℚ) := ∑ x : V, cycloZetaInt p ^ (BW b (F x)).val
    have hα_embed := cycloEmbedC_walshTransform_zero BV BW F b
    have hα0 : α = 0 := cycloEmbedC_int_injective p (by
      simp only [RingHom.comp_apply, map_zero]
      rw [hα_embed, hzero])
    have hα_fib : α = 1 + (d : 𝓞 (CyclotomicField p ℚ)) *
        ∑ β ∈ (imageFinset F).erase 0, cycloZetaInt p ^ (BW b β).val :=
      sum_isDToOne_eq_one_add_mul hdto1 hd hF0 hpre0
        (fun β ↦ cycloZetaInt p ^ (BW b β).val) (by simp)
    obtain ⟨a, ha⟩ := exists_sum_Ico_cycloZetaInt hp2
      (∑ β ∈ (imageFinset F).erase 0, cycloZetaInt p ^ (BW b β).val)
    have hα_ico : ∑ i ∈ Finset.Ico 1 p,
        (((d : ℤ) * a i - 1 : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i = 0 := by
      rw [← hα0, hα_fib, ha, one_eq_neg_sum_Ico_cycloZetaInt p, Finset.mul_sum,
        ← neg_one_mul (∑ i ∈ Finset.Ico 1 p, cycloZetaInt p ^ i), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    have h1 := sum_Ico_cycloZetaInt_eq_zero hp2 hα_ico 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    exact int_not_unit_of_one_lt hd (a 1) (by linear_combination h1)

/-- For a $d$-to-$1$ map with $d > 1$, $F(0) = 0$, and $|F^{-1}(0)| = 1$, whenever
$W_F(b, 0) = z$ for $z \in \mathbb{Z}$, we have $d \mid z - 1$ in $\mathbb{Z}$. -/
theorem dvd_sub_one_of_walshTransform_zero_eq_int_of_isDToOne {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV BW : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {d : ℕ} {F : V → V}
    (hdto1 : IsDToOne d F) (hd : 1 < d) (hF0 : F 0 = 0) (hpre0 : preimageCard F 0 = 1)
    {b : V} {z : ℤ} (hz : walshTransform (p := p) BV BW F b 0 = (z : ℂ)) :
    (d : ℤ) ∣ z - 1 := by
  have hp_cases : p = 2 ∨ 2 < p := by have := hp.out.two_le; omega
  rcases hp_cases with rfl | hp2
  · rw [walshTransform_zero_eq_one_add_mul_of_isDToOne BV BW hdto1 hd hF0 hpre0 b] at hz
    let c : ℤ := ∑ β ∈ (imageFinset F).erase 0, if BW b β = 0 then (1 : ℤ) else -1
    have hc : (∑ β ∈ (imageFinset F).erase 0, ZMod.stdAddChar (N := 2) (BW b β)) = (c : ℂ) := by
      simp only [c, Int.cast_sum]
      exact Finset.sum_congr rfl fun β _ ↦ stdAddChar_two_eq_int_cast (BW b β)
    rw [hc] at hz
    have hzeq : 1 + (d : ℤ) * c = z := by exact_mod_cast hz
    exact ⟨c, by linear_combination -hzeq⟩
  · let α : 𝓞 (CyclotomicField p ℚ) := ∑ x : V, cycloZetaInt p ^ (BW b (F x)).val
    have hα_embed := cycloEmbedC_walshTransform_zero BV BW F b
    have hαz : α = (z : 𝓞 (CyclotomicField p ℚ)) := cycloEmbedC_int_injective p (by
      simp only [RingHom.comp_apply, map_intCast]
      rw [hα_embed, hz])
    have hα_fib : α = 1 + (d : 𝓞 (CyclotomicField p ℚ)) *
        ∑ β ∈ (imageFinset F).erase 0, cycloZetaInt p ^ (BW b β).val :=
      sum_isDToOne_eq_one_add_mul hdto1 hd hF0 hpre0
        (fun β ↦ cycloZetaInt p ^ (BW b β).val) (by simp)
    obtain ⟨a, ha⟩ := exists_sum_Ico_cycloZetaInt hp2
      (∑ β ∈ (imageFinset F).erase 0, cycloZetaInt p ^ (BW b β).val)
    have hα_ico : ∑ i ∈ Finset.Ico 1 p,
        (((d : ℤ) * a i - 1 : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i =
        ∑ i ∈ Finset.Ico 1 p, ((-z : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
      calc
        ∑ i ∈ Finset.Ico 1 p,
            (((d : ℤ) * a i - 1 : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i =
            1 + (d : 𝓞 (CyclotomicField p ℚ)) *
              ∑ i ∈ Finset.Ico 1 p, (a i : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
          rw [one_eq_neg_sum_Ico_cycloZetaInt p, Finset.mul_sum,
            ← neg_one_mul (∑ i ∈ Finset.Ico 1 p, cycloZetaInt p ^ i), Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; ring
        _ = (z : 𝓞 (CyclotomicField p ℚ)) * 1 := by rw [← ha, ← hα_fib, hαz, mul_one]
        _ = ∑ i ∈ Finset.Ico 1 p, ((-z : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
          rw [one_eq_neg_sum_Ico_cycloZetaInt p, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; ring
    have h1 := eq_of_sum_Ico_cycloZetaInt_eq hp2 hα_ico 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    exact ⟨-a 1, by linear_combination h1⟩

private lemma cycloGaussSumInt_mul_pow_eq_sum_Ico {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    cycloGaussSumInt p * cycloZetaInt p ^ r.val =
      ∑ i ∈ Finset.Ico 1 p,
        ((quadraticChar (ZMod p) ((i : ZMod p) - r) -
          quadraticChar (ZMod p) (-r) : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
  unfold cycloGaussSumInt
  rw [Finset.sum_mul]
  have hpow_add : ∀ j : ZMod p,
      cycloZetaInt p ^ j.val * cycloZetaInt p ^ r.val = cycloZetaInt p ^ (j + r).val := fun j ↦ by
    conv_lhs => rw [← pow_add, ← Nat.mod_add_div (j.val + r.val) p]
    rw [pow_add, pow_mul, (cycloZetaInt_spec p).pow_eq_one, one_pow, mul_one, ← ZMod.val_add]
  have hbij1 : (∑ j : ZMod p,
      (quadraticChar (ZMod p) j : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ j.val *
        cycloZetaInt p ^ r.val) =
      ∑ k : ZMod p,
        (quadraticChar (ZMod p) (k - r) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ k.val := by
    refine Fintype.sum_bijective (· + r) (AddGroup.addRight_bijective r) _ _ fun j ↦ ?_
    rw [mul_assoc, hpow_add j, add_sub_cancel_right]
  rw [hbij1, ← Finset.add_sum_erase Finset.univ
    (fun k : ZMod p ↦
      (quadraticChar (ZMod p) (k - r) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ k.val)
    (Finset.mem_univ 0), zero_sub, ZMod.val_zero, pow_zero, one_eq_neg_sum_Ico_cycloZetaInt p]
  have herase_ico : (∑ k ∈ Finset.univ.erase (0 : ZMod p),
      (quadraticChar (ZMod p) (k - r) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ k.val) =
      ∑ i ∈ Finset.Ico 1 p,
        (quadraticChar (ZMod p) ((i : ZMod p) - r) : 𝓞 (CyclotomicField p ℚ)) *
          cycloZetaInt p ^ i := by
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
    · intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk0), k.val_lt⟩
    · intro k₁ _ k₂ _ heq
      exact ZMod.val_injective p heq
    · intro i hi
      obtain ⟨_, hip⟩ := Finset.mem_Ico.mp hi
      have hi_ne : ((i : ZMod p)) ≠ 0 := by
        intro h0
        have := ZMod.val_natCast_of_lt hip
        rw [h0, ZMod.val_zero] at this
        omega
      exact ⟨(i : ZMod p), Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ _⟩,
        ZMod.val_natCast_of_lt hip⟩
    · intro k _
      rw [ZMod.natCast_zmod_val]
  rw [herase_ico, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

private lemma exists_quadraticChar_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ y : ZMod p, y ≠ 0 ∧ quadraticChar (ZMod p) y = -1 := by
  by_contra! hall
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsum := quadraticChar_sum_zero (F := ZMod p) hchar
  rw [← Finset.add_sum_erase Finset.univ (quadraticChar (ZMod p)) (Finset.mem_univ 0),
    quadraticChar_zero, zero_add] at hsum
  have h1 : ∀ y ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) y = 1 := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    rcases quadraticChar_dichotomy hy0 with hpos | hneg
    · exact hpos
    · exact False.elim (hall y hy0 hneg)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
  omega

private lemma exists_shift_quadraticChar_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : ZMod p} (hr : r ≠ 0) :
    ∃ k : ZMod p, k ≠ 0 ∧ quadraticChar (ZMod p) (k - r) = quadraticChar (ZMod p) (-r) := by
  by_contra! hall
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hnegr_ne : (-r : ZMod p) ≠ 0 := neg_ne_zero.mpr hr
  have hs_pm : quadraticChar (ZMod p) (-r) = 1 ∨ quadraticChar (ZMod p) (-r) = -1 :=
    quadraticChar_dichotomy hnegr_ne
  have hsum := quadraticChar_sum_zero (F := ZMod p) hchar
  have hmem_negr : (-r : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨hnegr_ne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ (quadraticChar (ZMod p)) (Finset.mem_univ 0),
    quadraticChar_zero, zero_add,
    ← Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) (quadraticChar (ZMod p)) hmem_negr]
    at hsum
  have hrest : ∀ y ∈ (Finset.univ.erase (0 : ZMod p)).erase (-r),
      quadraticChar (ZMod p) y = -quadraticChar (ZMod p) (-r) := by
    intro y hy
    obtain ⟨hy_negr, hy_erase0⟩ := Finset.mem_erase.mp hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy_erase0).1
    have hyr0 : y + r ≠ 0 := fun h0 ↦ hy_negr (eq_neg_of_add_eq_zero_left h0)
    have hne_s : quadraticChar (ZMod p) y ≠ quadraticChar (ZMod p) (-r) := by
      have := hall (y + r) hyr0
      rwa [add_sub_cancel_right] at this
    rcases quadraticChar_dichotomy hy0 with h1 | hneg1 <;> rcases hs_pm with hs1 | hsneg1 <;>
      omega
  rw [Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem hmem_negr, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  rcases hs_pm with hs1 | hsneg1
  · rw [hs1] at hsum; omega
  · rw [hsneg1] at hsum; omega

/-- If $F : V \to V$ on a finite $\mathbb{F}_p$-vector space $V$ is plateaued and $d$-to-$1$ with
$d > 2$, $F(0) = 0$, and $|F^{-1}(0)| = 1$, then every zero-frequency Walsh coefficient
$W_F(b, 0)$ is a rational integer. -/
theorem walshTransform_zero_mem_int_of_isDToOne {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (BV BW : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) {d : ℕ} {F : V → V}
    (hplat : IsPlateaued (p := p) BV BW F) (hdto1 : IsDToOne d F) (hd : 2 < d)
    (hF0 : F 0 = 0) (hpre0 : preimageCard F 0 = 1) (b : V) :
    ∃ z : ℤ, walshTransform (p := p) BV BW F b 0 = (z : ℂ) := by
  have hp_cases : p = 2 ∨ 2 < p := by have := hp.out.two_le; omega
  rcases hp_cases with rfl | hp2
  · exact walshTransform_mem_int_of_two BV BW F b 0
  · by_cases hb : b = 0
    · subst hb
      rw [walshTransform_zero_zero]
      exact ⟨Fintype.card V, by push_cast; rfl⟩
    · let n : ℕ := Module.finrank (ZMod p) V
      have hcard : Fintype.card V = p ^ n := by
        have h := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
        rwa [ZMod.card] at h
      have hd1 : 1 < d := by omega
      have hne0 : walshTransform (p := p) BV BW F b 0 ≠ 0 :=
        walshTransform_zero_ne_zero_of_isDToOne BV BW hdto1 hd1 hF0 hpre0 b
      obtain ⟨t, ht⟩ := (isPlateaued_iff BV BW F).mp hplat b hb
      let α : 𝓞 (CyclotomicField p ℚ) := ∑ x : V, cycloZetaInt p ^ (BW b (F x)).val
      have hα_embed : cycloEmbedC p
          (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α) =
          walshTransform (p := p) BV BW F b 0 :=
        cycloEmbedC_walshTransform_zero BV BW F b
      have hnorm : ‖cycloEmbedC p
          (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) α)‖ ^ 2 =
          (p : ℝ) ^ (n + t) := by
        rw [hα_embed, walshTransform_eq_scalarWalshTransform]
        rw [walshTransform_eq_scalarWalshTransform] at hne0
        rcases (isTPlateauedScalar_iff BV t (fun x ↦ BW b (F x))).mp ht 0 with h0 | hamp
        · exact False.elim (hne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
        · rw [hamp, hcard, Nat.cast_pow, pow_add]
      have hα_fib : α = 1 + (d : 𝓞 (CyclotomicField p ℚ)) *
          ∑ β ∈ (imageFinset F).erase 0, cycloZetaInt p ^ (BW b β).val :=
        sum_isDToOne_eq_one_add_mul hdto1 hd1 hF0 hpre0
          (fun β ↦ cycloZetaInt p ^ (BW b β).val) (by simp)
      obtain ⟨a, ha⟩ := exists_sum_Ico_cycloZetaInt hp2
        (∑ β ∈ (imageFinset F).erase 0, cycloZetaInt p ^ (BW b β).val)
      have hα_rhs : α = ∑ i ∈ Finset.Ico 1 p,
          (((d : ℤ) * a i - 1 : ℤ) : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ i := by
        rw [hα_fib, ha, one_eq_neg_sum_Ico_cycloZetaInt p, Finset.mul_sum,
          ← neg_one_mul (∑ i ∈ Finset.Ico 1 p, cycloZetaInt p ^ i), Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast; ring
      rcases cycloInt_eq_of_norm_sq_eq_pow hp2 α (n + t) hnorm with
        ⟨_, ε, r, _, hα_even⟩ | ⟨_, ε, r, _, hα_odd⟩
      · by_cases hr0 : r = 0
        · subst hr0
          let z : ℤ := ε * (p : ℤ) ^ ((n + t) / 2)
          refine ⟨z, ?_⟩
          rw [← hα_embed, hα_even, ZMod.val_zero, pow_zero, mul_one]
          simp [z]
        · exfalso
          let m : ℤ := ε * (p : ℤ) ^ ((n + t) / 2)
          have hr_mem : r.val ∈ Finset.Ico 1 p :=
            Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).mpr hr0), r.val_lt⟩
          have hα_lhs : α = ∑ i ∈ Finset.Ico 1 p,
              ((if i = r.val then m else 0 : ℤ) : 𝓞 (CyclotomicField p ℚ)) *
                cycloZetaInt p ^ i := by
            have hite : (∑ i ∈ Finset.Ico 1 p,
                ((if i = r.val then m else 0 : ℤ) : 𝓞 (CyclotomicField p ℚ)) *
                  cycloZetaInt p ^ i) =
                (m : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ r.val := by
              have hfun : ∀ i ∈ Finset.Ico 1 p,
                  ((if i = r.val then m else 0 : ℤ) : 𝓞 (CyclotomicField p ℚ)) *
                    cycloZetaInt p ^ i =
                  if i = r.val then (m : 𝓞 (CyclotomicField p ℚ)) * cycloZetaInt p ^ r.val
                  else 0 := fun i _ ↦ by split_ifs with h <;> simp [h]
              rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq' (Finset.Ico 1 p) r.val,
                ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hr_mem)]
            rw [hite, hα_even]
            simp [m]
          let j : ℕ := if r.val = 1 then 2 else 1
          have hj_mem : j ∈ Finset.Ico 1 p := by
            by_cases h1 : r.val = 1 <;> simp only [j, h1, ↓reduceIte, Finset.mem_Ico] <;> omega
          have hj_ne : j ≠ r.val := by
            by_cases h1 : r.val = 1 <;> simp only [j, h1, ↓reduceIte] <;> omega
          have hcoeff := eq_of_sum_Ico_cycloZetaInt_eq hp2 (hα_lhs.symm.trans hα_rhs) j hj_mem
          simp only [hj_ne, ↓reduceIte] at hcoeff
          exact int_not_unit_of_one_lt hd1 (a j) (by linear_combination -hcoeff)
      · exfalso
        let M : ℤ := ε * (p : ℤ) ^ ((n + t - 1) / 2)
        have hα_lhs : α = ∑ i ∈ Finset.Ico 1 p,
            ((M * (quadraticChar (ZMod p) ((i : ZMod p) - r) -
              quadraticChar (ZMod p) (-r)) : ℤ) : 𝓞 (CyclotomicField p ℚ)) *
              cycloZetaInt p ^ i := by
          have hM : (ε : 𝓞 (CyclotomicField p ℚ)) *
              (p : 𝓞 (CyclotomicField p ℚ)) ^ ((n + t - 1) / 2) =
              (M : 𝓞 (CyclotomicField p ℚ)) := by simp [M]
          rw [hα_odd, mul_assoc, hM, cycloGaussSumInt_mul_pow_eq_sum_Ico r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; ring
        have hcoeff := eq_of_sum_Ico_cycloZetaInt_eq hp2 (hα_lhs.symm.trans hα_rhs)
        by_cases hr0 : r = 0
        · subst hr0
          have hc1 := hcoeff 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
          simp only [sub_zero, neg_zero, quadraticChar_zero, Nat.cast_one, map_one, mul_one] at hc1
          obtain ⟨y, hy0, hy_neg1⟩ := exists_quadraticChar_eq_neg_one hp2
          have hy_mem : y.val ∈ Finset.Ico 1 p :=
            Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero y).mpr hy0), y.val_lt⟩
          have hcy := hcoeff y.val hy_mem
          simp only [ZMod.natCast_zmod_val, sub_zero, neg_zero, quadraticChar_zero, hy_neg1]
            at hcy
          have hsum_two : (d : ℤ) * (a 1 + a y.val) = 2 := by linear_combination -hc1 - hcy
          have habs := congrArg Int.natAbs hsum_two
          rw [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 from rfl] at habs
          have hpos_abs : 0 < (a 1 + a y.val).natAbs := by
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0, mul_zero] at habs
            omega
          have hge : d ≤ d * (a 1 + a y.val).natAbs := Nat.le_mul_of_pos_right d hpos_abs
          omega
        · by_cases hp3 : p = 3
          · subst hp3
            have h30 : ((3 : ℕ) : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
            have hq0 : quadraticChar (ZMod 3) 0 = 0 := quadraticChar_zero
            have hq1_val : quadraticChar (ZMod 3) 1 = 1 := map_one _
            have hqneg1 : quadraticChar (ZMod 3) (-1) = -1 := by
              have hch : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
              have hneg := quadraticChar_neg_one (F := ZMod 3) hch
              rw [ZMod.card, ZMod.χ₄_nat_mod_four] at hneg
              exact hneg.trans (show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 by decide)
            have hr_val : r.val = 1 ∨ r.val = 2 := by
              have hlt := r.val_lt
              have hne := (ZMod.val_ne_zero r).mpr hr0
              omega
            have hc1 := hcoeff 1 (by decide)
            have hc2 := hcoeff 2 (by decide)
            rcases hr_val with hr1 | hr2
            · have hr_eq : r = 1 := by rw [← ZMod.natCast_zmod_val r, hr1, Nat.cast_one]
              rw [hr_eq] at hc1 hc2
              have heval1 : quadraticChar (ZMod 3) ((1 : ℕ) - 1) - quadraticChar (ZMod 3) (-1) =
                  1 := by rw [Nat.cast_one, sub_self, hq0, hqneg1]; norm_num
              have heval2 : quadraticChar (ZMod 3) ((2 : ℕ) - 1) - quadraticChar (ZMod 3) (-1) =
                  2 := by
                have h21 : ((2 : ℕ) : ZMod 3) - 1 = 1 := by norm_num
                rw [h21, hq1_val, hqneg1]; norm_num
              rw [heval1, mul_one] at hc1
              rw [heval2] at hc2
              exact int_not_unit_of_one_lt hd1 (2 * a 1 - a 2)
                (by linear_combination -2 * hc1 + hc2)
            · have h2_neg1 : ((2 : ℕ) : ZMod 3) = -1 := by
                push_cast at h30; linear_combination h30
              have hr_eq : r = -1 := by rw [← ZMod.natCast_zmod_val r, hr2, h2_neg1]
              rw [hr_eq] at hc1 hc2
              have heval1 : quadraticChar (ZMod 3) ((1 : ℕ) - (-1)) -
                  quadraticChar (ZMod 3) (-(-1)) = -2 := by
                have h11 : ((1 : ℕ) : ZMod 3) - (-1) = -1 := by
                  push_cast at h30 ⊢; linear_combination h30
                rw [h11, neg_neg, hqneg1, hq1_val]; norm_num
              have heval2 : quadraticChar (ZMod 3) ((2 : ℕ) - (-1)) -
                  quadraticChar (ZMod 3) (-(-1)) = -1 := by
                have h21 : ((2 : ℕ) : ZMod 3) - (-1) = 0 := by
                  push_cast at h30 ⊢; linear_combination h30
                rw [h21, neg_neg, hq0, hq1_val]; norm_num
              rw [heval1] at hc1
              rw [heval2] at hc2
              exact int_not_unit_of_one_lt hd1 (2 * a 2 - a 1)
                (by linear_combination -2 * hc2 + hc1)
          · have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp.out (by decide)
            have hp5 : 5 ≤ p := by omega
            obtain ⟨k, hk0, hk_eq⟩ := exists_shift_quadraticChar_eq hp5 hr0
            have hk_mem : k.val ∈ Finset.Ico 1 p :=
              Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk0), k.val_lt⟩
            have hck := hcoeff k.val hk_mem
            rw [ZMod.natCast_zmod_val, hk_eq, sub_self, mul_zero] at hck
            exact int_not_unit_of_one_lt hd1 (a k.val) (by linear_combination -hck)

/-- Specialization to `VecSpace p n` with standard dot-product pairing: if
$F : \mathbb{F}_p^n \to \mathbb{F}_p^n$ is plateaued and $d$-to-$1$ with $d > 2$, $F(0) = 0$, and
$|F^{-1}(0)| = 1$, then $W_F(b, 0) \in \mathbb{Z}$ for every $b \in \mathbb{F}_p^n$. -/
theorem lem_podd_vecSpace {p : ℕ} [Fact p.Prime] {n d : ℕ} {F : VecSpace p n → VecSpace p n}
    (hplat : IsPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p n) F)
    (hdto1 : IsDToOne d F) (hd : 2 < d) (hF0 : F 0 = 0) (hpre0 : preimageCard F 0 = 1)
    (b : VecSpace p n) :
    ∃ z : ℤ, walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p n) F b 0 = (z : ℂ) :=
  walshTransform_zero_mem_int_of_isDToOne (vecDotPairing p n) (vecDotPairing p n)
    hplat hdto1 hd hF0 hpre0 b

end AppendixADToOneIntegrality

/-! ### Odd-Characteristic Non-Vacuity Witness on `VecSpace 3 2` -/

section Witnesses

/-- Explicit quadratic $4$-to-$1$ plateaued mapping $x \mapsto (x_0^2 + x_1^2, 0)$ on
$\mathbb{F}_3^2 \to \mathbb{F}_3^2$. -/
def normQuadVec32 (x : VecSpace 3 2) : VecSpace 3 2 := ![x 0 ^ 2 + x 1 ^ 2, 0]

/-- Formula for `normQuadVec32` at $x$. -/
@[simp, grind =]
lemma normQuadVec32_apply (x : VecSpace 3 2) : normQuadVec32 x = ![x 0 ^ 2 + x 1 ^ 2, 0] := by rfl

private lemma fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] fact_prime_three

private lemma card_vecSpace_three_two : Fintype.card (VecSpace 3 2) = 9 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

private lemma norm_sq_scalarWalshTransform_eq_autocorrelation {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (f : V → ZMod p) (a : V) :
    ((‖scalarWalshTransform (p := p) BV f a‖ ^ 2 : ℝ) : ℂ) =
      ∑ u : V, ZMod.stdAddChar (-BV a u) * ∑ y : V, ZMod.stdAddChar (f (y + u) - f y) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, scalarWalshTransform_def,
    map_sum]
  simp_rw [starRingEnd_stdAddChar, Finset.sum_mul, Finset.mul_sum]
  have hbij : ∀ y : V,
      (∑ x : V, ZMod.stdAddChar (-(f y - BV a y)) * ZMod.stdAddChar (f x - BV a x)) =
      ∑ u : V, ZMod.stdAddChar (-BV a u) * ZMod.stdAddChar (f (y + u) - f y) := fun y ↦ by
    refine (Fintype.sum_bijective (y + ·) (AddGroup.addLeft_bijective y)
      (fun u ↦ ZMod.stdAddChar (-BV a u) * ZMod.stdAddChar (f (y + u) - f y))
      (fun x ↦ ZMod.stdAddChar (-(f y - BV a y)) * ZMod.stdAddChar (f x - BV a x)) fun u ↦ ?_).symm
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, (BV a).map_add]
    congr 1; ring
  simp_rw [hbij]
  rw [Finset.sum_comm]

/-- On $\mathbb{F}_3^2$, `normQuadVec32` is plateaued and $4$-to-$1$ with `normQuadVec32 0 = 0`,
`preimageCard normQuadVec32 0 = 1`, and rational-integer zero-frequency Walsh coefficients. -/
theorem normQuadVec32_plateaued_dToOne_witness :
    IsPlateaued (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2) normQuadVec32 ∧
      IsDToOne 4 normQuadVec32 ∧
      normQuadVec32 0 = 0 ∧
      preimageCard normQuadVec32 0 = 1 ∧
      ∀ b : VecSpace 3 2, ∃ z : ℤ,
        walshTransform (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2)
          normQuadVec32 b 0 = (z : ℂ) := by
  have h0 : normQuadVec32 0 = 0 := by ext i; fin_cases i <;> decide
  have hpre0 : preimageCard normQuadVec32 0 = 1 := by
    rw [preimageCard_eq_card_filter]; decide
  have hdto1 : IsDToOne 4 normQuadVec32 := by
    rw [isDToOne_def]
    refine ⟨by decide, 0, ⟨hpre0, fun β hβ ↦ ?_⟩, ?_⟩
    · rw [preimageCard_eq_card_filter]
      revert β hβ; decide
    · intro β hβ
      have h1 : preimageCard normQuadVec32 β = 1 := hβ.1
      rw [preimageCard_eq_card_filter] at h1
      clear hβ
      revert β h1; decide
  have hplat : IsPlateaued (p := 3) (vecDotPairing 3 2) (vecDotPairing 3 2) normQuadVec32 := by
    rw [isPlateaued_iff]
    intro b _
    by_cases hb0 : b 0 = 0
    · refine ⟨2, (isTPlateauedScalar_iff _ 2 _).mpr fun a ↦ ?_⟩
      have hzero_comp : ∀ x : VecSpace 3 2, vecDotPairing 3 2 b (normQuadVec32 x) = 0 := fun x ↦ by
        simp [vecDotPairing_apply, dotProduct, Fin.sum_univ_two, hb0]
      have hsum : scalarWalshTransform (p := 3) (vecDotPairing 3 2)
          (fun x ↦ vecDotPairing 3 2 b (normQuadVec32 x)) a =
          ∑ x : VecSpace 3 2, ZMod.stdAddChar (vecDotPairing 3 2 (-a) x) := by
        rw [scalarWalshTransform_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hlin : -vecDotPairing 3 2 a x = vecDotPairing 3 2 (-a) x := by simp
        rw [hzero_comp x, zero_sub, hlin]
      rw [hsum, sum_stdAddChar_vecDotPairing]
      split_ifs
      · right; rw [card_vecSpace_three_two]; norm_num
      · left; norm_num
    · refine ⟨0, (isTPlateauedScalar_iff _ 0 _).mpr fun a ↦ Or.inr ?_⟩
      have hC : ((‖scalarWalshTransform (p := 3) (vecDotPairing 3 2)
          (fun x ↦ vecDotPairing 3 2 b (normQuadVec32 x)) a‖ ^ 2 : ℝ) : ℂ) = 9 := by
        rw [norm_sq_scalarWalshTransform_eq_autocorrelation]
        have hdiff : ∀ y u : VecSpace 3 2,
            vecDotPairing 3 2 b (normQuadVec32 (y + u)) -
              vecDotPairing 3 2 b (normQuadVec32 y) =
              vecDotPairing 3 2 ![2 * b 0 * u 0, 2 * b 0 * u 1] y +
                vecDotPairing 3 2 b (normQuadVec32 u) := fun y u ↦ by
          simp only [vecDotPairing_apply, normQuadVec32_apply, dotProduct, Fin.sum_univ_two,
            Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
          ring
        have hinner : ∀ u : VecSpace 3 2,
            (∑ y : VecSpace 3 2, ZMod.stdAddChar (N := 3)
              (vecDotPairing 3 2 b (normQuadVec32 (y + u)) -
                vecDotPairing 3 2 b (normQuadVec32 y))) =
              if u = 0 then (9 : ℂ) else 0 := fun u ↦ by
          have hpull : (∑ y : VecSpace 3 2, ZMod.stdAddChar (N := 3)
              (vecDotPairing 3 2 b (normQuadVec32 (y + u)) -
                vecDotPairing 3 2 b (normQuadVec32 y))) =
              ZMod.stdAddChar (vecDotPairing 3 2 b (normQuadVec32 u)) *
                ∑ y : VecSpace 3 2,
                  ZMod.stdAddChar (vecDotPairing 3 2 ![2 * b 0 * u 0, 2 * b 0 * u 1] y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hdiff y u, add_comm, AddChar.map_add_eq_mul]
          rw [hpull, sum_stdAddChar_vecDotPairing]
          by_cases hu0 : u = 0
          · subst hu0
            simp
          · have hv_ne : (![2 * b 0 * u 0, 2 * b 0 * u 1] : VecSpace 3 2) ≠ 0 := by
              intro hv0
              apply hu0
              have h2b : 2 * b 0 ≠ 0 := mul_ne_zero (by decide) hb0
              have hu0_0 : u 0 = 0 :=
                (mul_eq_zero.mp (congrFun hv0 0)).resolve_left h2b
              have hu0_1 : u 1 = 0 :=
                (mul_eq_zero.mp (congrFun hv0 1)).resolve_left h2b
              ext i; fin_cases i
              · exact hu0_0
              · exact hu0_1
            simp [hu0, hv_ne]
        simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, map_zero, neg_zero,
          AddChar.map_zero_eq_one, one_mul]
      have hR : ‖scalarWalshTransform (p := 3) (vecDotPairing 3 2)
          (fun x ↦ vecDotPairing 3 2 b (normQuadVec32 x)) a‖ ^ 2 = 9 := by
        exact_mod_cast hC
      rw [hR, card_vecSpace_three_two]; norm_num
  exact ⟨hplat, hdto1, h0, hpre0, lem_podd_vecSpace hplat hdto1 (by decide) h0 hpre0⟩

end Witnesses

end Papers.arxiv_2410_00611
