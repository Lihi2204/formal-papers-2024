module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Karishan Kumar, "On
   characterization of prime divisors of the index of a quadrinomial", arXiv:2408.14524,
   https://arxiv.org/abs/2408.14524. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14524.Theorem12Conditions
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Case (6) Subcases of Theorem 1.2 for Quadrinomials

This module proves the exact index non-divisibility equivalences for all five subcases of
Case (6) (`p ∤ abc`) of Theorem 1.2 of Chatterjee and Kumar
(`arXiv:2408.14524v1`):

* Case (6)(I)(i) (`p` odd, `p ∣ (n - 1)`, repaired):
  `prime_not_dvd_index_quadrinomial_case6_odd_sub1`.
* Case (6)(I)(ii) (`p` odd, `p ∣ n`, repaired):
  `prime_not_dvd_index_quadrinomial_case6_odd_sub2`.
* Case (6)(I)(iii) (`p` odd, `p ∤ n(n - 1)`, repaired):
  `prime_not_dvd_index_quadrinomial_case6_odd_sub3`.
* Case (6)(II)(i) (`p = 2`, `n` even):
  `prime_not_dvd_index_quadrinomial_case6_even_sub1`.
* Case (6)(II)(ii) (`p = 2`, `n` odd):
  `prime_not_dvd_index_quadrinomial_case6_even_sub2`.

## Main declarations

* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case6_odd_sub1`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case6_odd_sub2`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case6_odd_sub3`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case6_even_sub1`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case6_even_sub2`

## Source correspondence

* Theorem 1.2 (`\label{th1}`, lines 182–203; proofs on lines 364–459).

## Formalization Notes

* Case (6)(I)(i) uses $p^{r_0}$ ($p^{r_0} \parallel n - 1$) in $v_0 = (c + a(-b)^{p^{r_0}})/p$ and
  tests $(-v_0)^{n-1} + b v_1^{n-1}$ rather than the degree-$n$ product containing the
  multiplicity-$1$ factor $(-v_0 + a v_1)$.
* Cases (6)(I)(ii)–(iii) quantify over roots $\zeta \in \overline{\mathbb{F}}_p$ satisfying both
  the quadratic relation and the derivative relation so that quadratic non-residue discriminants
  and non-repeated roots are handled accurately.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-- **Theorem 1.2, Case (6)(I)(i) (repaired):** when `p` is an odd prime with `p ∤ abc` and
`p ∣ (n - 1)` (`4 < n`), `p ∤ [𝓞 K : ℤ[θ]]` if and only if `thm12Case6OddSub1 n a b c p`. -/
theorem prime_not_dvd_index_quadrinomial_case6_odd_sub1 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime] (_hp_odd : Odd p)
    (hpabc : ¬ (p : ℤ) ∣ (a * b * c)) (hpn1 : (p : ℤ) ∣ ((n : ℤ) - 1)) :
    ¬ p ∣ θ.index ↔ thm12Case6OddSub1 n a b c p := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  have hpc : ¬ (p : ℤ) ∣ c := fun h ↦ hpabc (dvd_mul_of_dvd_right h (a * b))
  let φp := Int.castRingHom (ZMod p)
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hb_nz : ι (b : ZMod p) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hpb)
  rw [thm12Case6OddSub1_def]
  dsimp only
  by_cases habc_mod : ¬ (p : ℤ) ∣ (a * b - c)
  · simp only [eq_true habc_mod, true_or, iff_true]
    refine (not_dvd_index_iff_forall_repeated_root θ (p := p)).mpr ?_
    intro ζ hf0 hdf0
    have hn1_zero : ((n : ZMod p) - 1) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - 1) p).mpr hpn1
    have hn_one : (n : ZMod p) = 1 := sub_eq_zero.mp hn1_zero
    rw [hmin, map_quadrinomial] at hf0
    rw [hmin, map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n),
      hn1_zero, hn_one, mul_zero, C_0, zero_mul, add_zero, C_1, one_mul] at hdf0
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hf0 hdf0
    have hζ_pow : ζ ^ (n - 1) = -ι (b : ZMod p) := eq_neg_of_add_eq_zero_left hdf0
    have hexp : n = 1 + (n - 1) := by omega
    have hζn : ζ ^ n = ζ * ζ ^ (n - 1) := by nth_rw 1 [hexp]; rw [pow_add, pow_one]
    rw [hζn, hζ_pow] at hf0
    simp only [map_intCast] at hf0
    have hmod_zero : ((a * b - c : ℤ) : AlgebraicClosure (ZMod p)) = 0 := by
      push_cast
      linear_combination -hf0
    exact False.elim (habc_mod ((intCast_algClosure_eq_zero_iff (a * b - c)).mp hmod_zero))
  · push Not at habc_mod
    simp only [habc_mod, not_true_eq_false, false_or]
    have hpn1_nat : p ∣ (n - 1) := by
      have h1 : (p : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by rwa [Nat.cast_sub (by omega : 1 ≤ n)]
      exact Int.ofNat_dvd.mp h1
    have hn1_ne : n - 1 ≠ 0 := by omega
    let r₀ : ℕ := (n - 1).factorization p
    have hr₀ : 1 ≤ r₀ := hp.factorization_pos_of_dvd hn1_ne hpn1_nat
    have he : 2 ≤ p ^ r₀ := by
      calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r₀ := Nat.pow_le_pow_right hp.pos hr₀
    let m₀ : ℕ := (n - 1) / p ^ r₀
    have hm₀_mul : p ^ r₀ * m₀ = n - 1 := Nat.ordProj_mul_ordCompl_eq_self (n - 1) p
    have hm₀_ndvd : ¬ p ∣ m₀ := Nat.not_dvd_ordCompl hp hn1_ne
    have hm₀_pos : 1 ≤ m₀ := Nat.ordCompl_pos p hn1_ne
    let v₁ : ℤ := (b + (-b) ^ (p ^ r₀)) / (p : ℤ)
    let v₀ : ℤ := (c + a * (-b) ^ (p ^ r₀)) / (p : ℤ)
    have hv₁_dvd : (p : ℤ) ∣ (b + (-b) ^ (p ^ r₀)) := int_dvd_add_neg_pow_prime_pow b hp r₀
    have hv₁_eq : b + (-b) ^ (p ^ r₀) = (p : ℤ) * v₁ := (Int.mul_ediv_cancel' hv₁_dvd).symm
    have hv₀_dvd : (p : ℤ) ∣ (c + a * (-b) ^ (p ^ r₀)) := by
      have h1 : c + a * (-b) ^ (p ^ r₀) = -(a * b - c) + a * (b + (-b) ^ (p ^ r₀)) := by ring
      rw [h1]
      exact dvd_add (dvd_neg.mpr habc_mod) (dvd_mul_of_dvd_right hv₁_dvd a)
    have hv₀_eq : c + a * (-b) ^ (p ^ r₀) = (p : ℤ) * v₀ := (Int.mul_ediv_cancel' hv₀_dvd).symm
    let L_int : ℤ[X] := X + C a
    let G_int : ℤ[X] := X ^ m₀ + C b
    have hL_mon : L_int.Monic := monic_X_add_C a
    have hG_mon : G_int.Monic := monic_X_pow_add_C b (by omega : m₀ ≠ 0)
    have hL_deg : L_int.natDegree ≤ 1 := by dsimp [L_int]; rw [natDegree_X_add_C]
    have hb_zmod : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hpb
    have hG_sep : (G_int.map φp).Separable := by
      have hmap : G_int.map φp = X ^ m₀ + C (b : ZMod p) := by simp [G_int, φp]
      rw [hmap]
      exact separable_X_pow_add_C hm₀_ndvd hb_zmod
    obtain ⟨W, hW⟩ := exists_sub_C_pow_prime_pow G_int b hp r₀
    have hG_sub : G_int - C b = X ^ m₀ := by simp [G_int]
    have hXm_pow : (X ^ m₀ : ℤ[X]) ^ (p ^ r₀) = X ^ (n - 1) := by
      rw [← pow_mul, mul_comm, hm₀_mul]
    let H : ℤ[X] := L_int * G_int * W + C v₁ * X + C v₀
    have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - L_int * G_int ^ (p ^ r₀) := by
      rw [hG_sub, hXm_pow] at hW
      have hexp : n = 1 + (n - 1) := by omega
      have hXn : (X : ℤ[X]) ^ n + C a * X ^ (n - 1) = (X + C a) * X ^ (n - 1) := by
        nth_rw 1 [hexp]; rw [pow_add, pow_one]; ring
      have hW' : (X + C a) * X ^ (n - 1) =
          (X + C a) * G_int ^ (p ^ r₀) + C (p : ℤ) * (L_int * G_int * W) +
            (X + C a) * C ((-b) ^ (p ^ r₀)) := by
        dsimp [L_int]
        linear_combination (X + C a) * hW
      have hv₁_C : C b + C ((-b) ^ (p ^ r₀)) = C (p : ℤ) * C v₁ := by
        rw [← C_add, ← C_mul, ← hv₁_eq]
      have hv₀_C : C c + C a * C ((-b) ^ (p ^ r₀)) = C (p : ℤ) * C v₀ := by
        rw [← C_mul, ← C_add, ← C_mul, ← hv₀_eq]
      rw [hmin, quadrinomial_def, hXn, hW']
      dsimp [H, L_int]
      calc
        C (p : ℤ) * ((X + C a) * G_int * W + C v₁ * X + C v₀)
          = C (p : ℤ) * ((X + C a) * G_int * W) +
              (C (p : ℤ) * C v₁) * X + C (p : ℤ) * C v₀ := by ring
        _ = C (p : ℤ) * ((X + C a) * G_int * W) + (C b + C ((-b) ^ (p ^ r₀))) * X +
              (C c + C a * C ((-b) ^ (p ^ r₀))) := by rw [hv₁_C, hv₀_C]
        _ = (X + C a) * G_int ^ (p ^ r₀) + C (p : ℤ) * ((X + C a) * G_int * W) +
              (X + C a) * C ((-b) ^ (p ^ r₀)) + C b * X + C c -
              (X + C a) * G_int ^ (p ^ r₀) := by ring
    refine (not_dvd_index_iff_forall_root_of_separable_pow θ he L_int G_int H hL_mon hG_mon
      hL_deg hG_sep hH).trans ?_
    have hH_eval : ∀ ζ : AlgebraicClosure (ZMod p),
        aeval ζ (G_int.map φp) = 0 →
          aeval ζ (H.map φp) =
            (v₁ : AlgebraicClosure (ZMod p)) * ζ + (v₀ : AlgebraicClosure (ZMod p)) := by
      intro ζ hG0
      have hmap : H.map φp = L_int.map φp * G_int.map φp * W.map φp +
          C (v₁ : ZMod p) * X + C (v₀ : ZMod p) := by simp [H, φp]
      rw [hmap]
      simp [hG0]
    have hG_root_iff : ∀ ζ : AlgebraicClosure (ZMod p),
        aeval ζ (G_int.map φp) = 0 ↔ ζ ^ (n - 1) + (b : AlgebraicClosure (ZMod p)) = 0 := by
      intro ζ
      have hmap : G_int.map φp = X ^ m₀ + C (b : ZMod p) := by simp [G_int, φp]
      rw [hmap, map_add, map_pow, aeval_X, aeval_C, map_intCast]
      have hpow_iff : ζ ^ m₀ + (b : AlgebraicClosure (ZMod p)) = 0 ↔
          (ζ ^ m₀ + (b : AlgebraicClosure (ZMod p))) ^ (p ^ r₀) = 0 :=
        (pow_eq_zero_iff (pow_ne_zero r₀ hp.ne_zero)).symm
      rw [hpow_iff, add_pow_char_pow, ← pow_mul, mul_comm, hm₀_mul,
        ← map_intCast ι b, algClosure_zmod_pow_prime_pow]
    have hexists_root : ∃ ζ : AlgebraicClosure (ZMod p), aeval ζ (G_int.map φp) = 0 := by
      have hdeg : (G_int.map φp).degree ≠ 0 := by
        rw [hG_mon.degree_map, degree_eq_natDegree hG_mon.ne_zero]
        dsimp [G_int]
        rw [natDegree_X_pow_add_C]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) (G_int.map φp) hdeg
    change (∀ ζ : AlgebraicClosure (ZMod p),
        aeval ζ (G_int.map φp) = 0 → aeval ζ (H.map φp) ≠ 0) ↔
      ((p : ℤ) ∣ v₁ ∧ ¬ (p : ℤ) ∣ v₀) ∨
        ¬ (p : ℤ) ∣ (v₁ * ((-v₀) ^ (n - 1) + b * v₁ ^ (n - 1)))
    by_cases hv₁ : (p : ℤ) ∣ v₁
    · have hv₁_zero : (v₁ : AlgebraicClosure (ZMod p)) = 0 :=
        (intCast_algClosure_eq_zero_iff v₁).mpr hv₁
      have hdvd_prod : (p : ℤ) ∣ (v₁ * ((-v₀) ^ (n - 1) + b * v₁ ^ (n - 1))) :=
        dvd_mul_of_dvd_left hv₁ _
      by_cases hv₀ : (p : ℤ) ∣ v₀
      · have hv₀_zero : (v₀ : AlgebraicClosure (ZMod p)) = 0 :=
          (intCast_algClosure_eq_zero_iff v₀).mpr hv₀
        constructor
        · intro hall
          obtain ⟨ζ, hζ⟩ := hexists_root
          exfalso
          apply hall ζ hζ
          rw [hH_eval ζ hζ, hv₁_zero, hv₀_zero, zero_mul, add_zero]
        · rintro (⟨_, hnv₀⟩ | hnp)
          · exact False.elim (hnv₀ hv₀)
          · exact False.elim (hnp hdvd_prod)
      · have hv₀_nz : (v₀ : AlgebraicClosure (ZMod p)) ≠ 0 :=
          mt (intCast_algClosure_eq_zero_iff v₀).mp hv₀
        refine ⟨fun _ ↦ Or.inl ⟨hv₁, hv₀⟩, fun _ ζ hζ ↦ ?_⟩
        rw [hH_eval ζ hζ, hv₁_zero, zero_mul, zero_add]
        exact hv₀_nz
    · have hv₁_nz : (v₁ : AlgebraicClosure (ZMod p)) ≠ 0 :=
        mt (intCast_algClosure_eq_zero_iff v₁).mp hv₁
      rw [hp_int.dvd_mul]
      simp only [hv₁, false_and, false_or]
      let ζ₀ : AlgebraicClosure (ZMod p) :=
        -(v₀ : AlgebraicClosure (ZMod p)) / (v₁ : AlgebraicClosure (ZMod p))
      have hlin_zero : ∀ ζ : AlgebraicClosure (ZMod p),
          (v₁ : AlgebraicClosure (ZMod p)) * ζ + (v₀ : AlgebraicClosure (ZMod p)) = 0 ↔
            ζ = ζ₀ := by
        intro ζ
        dsimp [ζ₀]
        constructor
        · intro h
          rw [eq_div_iff hv₁_nz]
          linear_combination h
        · rintro rfl
          rw [mul_div_cancel₀ _ hv₁_nz, neg_add_cancel]
      have hζ₀_root : ζ₀ ^ (n - 1) + (b : AlgebraicClosure (ZMod p)) = 0 ↔
          (p : ℤ) ∣ ((-v₀) ^ (n - 1) + b * v₁ ^ (n - 1)) := by
        have hvpow_nz : (v₁ : AlgebraicClosure (ZMod p)) ^ (n - 1) ≠ 0 :=
          pow_ne_zero (n - 1) hv₁_nz
        have hcalc : (v₁ : AlgebraicClosure (ZMod p)) ^ (n - 1) *
            (ζ₀ ^ (n - 1) + (b : AlgebraicClosure (ZMod p))) =
              (((-v₀) ^ (n - 1) + b * v₁ ^ (n - 1) : ℤ) : AlgebraicClosure (ZMod p)) := by
          dsimp [ζ₀]
          rw [div_pow, mul_add, mul_div_cancel₀ _ hvpow_nz]
          push_cast
          ring
        rw [← intCast_algClosure_eq_zero_iff, ← hcalc]
        exact ⟨fun h ↦ by rw [h, mul_zero],
          fun h ↦ (mul_eq_zero.mp h).resolve_left hvpow_nz⟩
      constructor
      · intro hall hdvd
        have hGζ₀ : aeval ζ₀ (G_int.map φp) = 0 := (hG_root_iff ζ₀).mpr (hζ₀_root.mpr hdvd)
        apply hall ζ₀ hGζ₀
        rw [hH_eval ζ₀ hGζ₀, (hlin_zero ζ₀).mpr rfl]
      · intro hndvd ζ hζ hH0
        rw [hH_eval ζ hζ, hlin_zero ζ] at hH0
        subst hH0
        exact hndvd (hζ₀_root.mp ((hG_root_iff ζ₀).mp hζ))

/-- **Theorem 1.2, Case (6)(I)(ii) (repaired):** when `p` is prime with `p ∤ abc` and `p ∣ n`
(`4 < n`), `p ∤ [𝓞 K : ℤ[θ]]` if and only if
`thm12Case6OddSub2 n a b c p ((dedekindCofactor (minpoly ℤ θ.1) p).map φp)`. -/
theorem prime_not_dvd_index_quadrinomial_case6_odd_sub2 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpabc : ¬ (p : ℤ) ∣ (a * b * c)) (hpn : (p : ℤ) ∣ (n : ℤ)) :
    ¬ p ∣ θ.index ↔
      thm12Case6OddSub2 n a b c p
        ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  let φp := Int.castRingHom (ZMod p)
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have ha_nz : ι (a : ZMod p) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hpa)
  have hb_nz : ι (b : ZMod p) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hpb)
  have hn_zero : (n : ZMod p) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mpr hpn
  refine (not_dvd_index_iff_forall_repeated_root θ (p := p)).trans ?_
  rw [thm12Case6OddSub2_def]
  dsimp only
  refine forall_congr' fun ζ ↦ ?_
  have hrep : (aeval ζ ((minpoly ℤ θ.1).map φp) = 0 ∧
        aeval ζ (derivative ((minpoly ℤ θ.1).map φp)) = 0) ↔
      (ζ ^ 2 + 2 * ι (a : ZMod p) * ζ +
          ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p))⁻¹ = 0 ∧
        ι (a : ZMod p) * ζ ^ (n - 2) = ι (b : ZMod p)) := by
    rw [hmin, map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n),
      hn_zero, C_0, zero_mul, zero_add, zero_sub, C_mul, map_neg, C_1]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg, map_one]
    have hexp1 : n = 2 + (n - 2) := by omega
    have hexp2 : n - 1 = 1 + (n - 2) := by omega
    have hζn : ζ ^ n = ζ ^ (n - 2) * ζ ^ 2 := by nth_rw 1 [hexp1]; rw [pow_add, mul_comm]
    have hζn1 : ζ ^ (n - 1) = ζ ^ (n - 2) * ζ := by
      nth_rw 1 [hexp2]; rw [pow_add, pow_one, mul_comm]
    constructor
    · rintro ⟨hf0, hdf0⟩
      have hderiv : ι (a : ZMod p) * ζ ^ (n - 2) = ι (b : ZMod p) := by
        linear_combination -hdf0
      refine ⟨?_, hderiv⟩
      have hmul : ι (b : ZMod p) *
          (ζ ^ 2 + 2 * ι (a : ZMod p) * ζ +
            ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p))⁻¹) = 0 := by
        calc
          ι (b : ZMod p) *
              (ζ ^ 2 + 2 * ι (a : ZMod p) * ζ +
                ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p))⁻¹)
            = ι (b : ZMod p) * ζ ^ 2 + ι (a : ZMod p) * (ι (b : ZMod p) * ζ) +
                ι (a : ZMod p) * ι (b : ZMod p) * ζ +
                ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p) * (ι (b : ZMod p))⁻¹) := by ring
          _ = (ι (a : ZMod p) * ζ ^ (n - 2)) * ζ ^ 2 +
                ι (a : ZMod p) * ((ι (a : ZMod p) * ζ ^ (n - 2)) * ζ) +
                ι (a : ZMod p) * ι (b : ZMod p) * ζ +
                ι (a : ZMod p) * ι (c : ZMod p) * 1 := by
            rw [hderiv, mul_inv_cancel₀ hb_nz]
          _ = ι (a : ZMod p) * (ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) +
                ι (b : ZMod p) * ζ + ι (c : ZMod p)) := by
            rw [hζn, hζn1]; ring
          _ = 0 := by rw [hf0, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hb_nz
    · rintro ⟨hquad, hderiv⟩
      refine ⟨?_, by linear_combination -hderiv⟩
      have hmul : ι (a : ZMod p) *
          (ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (b : ZMod p) * ζ + ι (c : ZMod p)) = 0 := by
        calc
          ι (a : ZMod p) *
              (ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (b : ZMod p) * ζ + ι (c : ZMod p))
            = (ι (a : ZMod p) * ζ ^ (n - 2)) * ζ ^ 2 +
                ι (a : ZMod p) * ((ι (a : ZMod p) * ζ ^ (n - 2)) * ζ) +
                ι (a : ZMod p) * ι (b : ZMod p) * ζ +
                ι (a : ZMod p) * ι (c : ZMod p) * 1 := by
              rw [hζn, hζn1]; ring
          _ = ι (b : ZMod p) * ζ ^ 2 + ι (a : ZMod p) * (ι (b : ZMod p) * ζ) +
                ι (a : ZMod p) * ι (b : ZMod p) * ζ +
                ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p) * (ι (b : ZMod p))⁻¹) := by
              rw [hderiv, mul_inv_cancel₀ hb_nz]
          _ = ι (b : ZMod p) *
                (ζ ^ 2 + 2 * ι (a : ZMod p) * ζ +
                  ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p))⁻¹) := by ring
          _ = 0 := by rw [hquad, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left ha_nz
  exact ⟨fun h h1 h2 ↦ h (hrep.mpr ⟨h1, h2⟩).1 (hrep.mpr ⟨h1, h2⟩).2,
    fun h hf0 hdf0 ↦ h (hrep.mp ⟨hf0, hdf0⟩).1 (hrep.mp ⟨hf0, hdf0⟩).2⟩

/-- **Theorem 1.2, Case (6)(I)(iii) (repaired):** when `p` is prime with `p ∤ abc` and
`p ∤ n(n - 1)` (`4 < n`), `p ∤ [𝓞 K : ℤ[θ]]` if and only if
`thm12Case6OddSub3 n a b c p ((dedekindCofactor (minpoly ℤ θ.1) p).map φp)`. -/
theorem prime_not_dvd_index_quadrinomial_case6_odd_sub3 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpabc : ¬ (p : ℤ) ∣ (a * b * c)) (hpnn1 : ¬ (p : ℤ) ∣ ((n : ℤ) * ((n : ℤ) - 1))) :
    ¬ p ∣ θ.index ↔
      thm12Case6OddSub3 n a b c p
        ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  have hpn1 : ¬ (p : ℤ) ∣ ((n : ℤ) - 1) := fun h ↦ hpnn1 (dvd_mul_of_dvd_right h _)
  let φp := Int.castRingHom (ZMod p)
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hb_nz : ι (b : ZMod p) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hpb)
  have h1n_nz : ι (1 - (n : ZMod p)) ≠ 0 := by
    rw [map_ne_zero_iff _ (RingHom.injective _)]
    intro h0
    apply hpn1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h' : (n : ZMod p) - 1 = 0 := by linear_combination -h0
    simpa using h'
  let d_val := ι ((b : ZMod p) - (n : ZMod p) * (b : ZMod p))
  have hd_val_nz : d_val ≠ 0 := by
    have hd_eq : d_val = ι (b : ZMod p) * ι (1 - (n : ZMod p)) := by
      dsimp [d_val]; rw [← map_mul]; congr 1; ring
    rw [hd_eq]
    exact mul_ne_zero hb_nz h1n_nz
  refine (not_dvd_index_iff_forall_repeated_root θ (p := p)).trans ?_
  rw [thm12Case6OddSub3_def]
  dsimp only
  refine forall_congr' fun ζ ↦ ?_
  let q₁ := d_val⁻¹ * ι ((a : ZMod p) * (b : ZMod p) -
    ((n : ZMod p) - 1) * (a : ZMod p) * (b : ZMod p) - (c : ZMod p) * (n : ZMod p))
  let q₀ := -(d_val⁻¹ * ι (((n : ZMod p) - 1) * (a : ZMod p) * (c : ZMod p)))
  have hrep : (aeval ζ ((minpoly ℤ θ.1).map φp) = 0 ∧
        aeval ζ (derivative ((minpoly ℤ θ.1).map φp)) = 0) ↔
      (ζ ^ 2 + q₁ * ζ + q₀ = 0 ∧
        ζ ^ (n - 2) * (ι (n : ZMod p) * ζ + ι ((a : ZMod p) * ((n : ZMod p) - 1))) +
          ι (b : ZMod p) = 0) := by
    have ha_mul : ι ((a : ZMod p) * ((n : ZMod p) - 1)) =
        ι (a : ZMod p) * ι ((n : ZMod p) - 1) := map_mul _ _ _
    rw [hmin, map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n),
      C_mul, ha_mul]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    have hexp1 : n = 2 + (n - 2) := by omega
    have hexp2 : n - 1 = 1 + (n - 2) := by omega
    have hζn : ζ ^ n = ζ ^ (n - 2) * ζ ^ 2 := by nth_rw 1 [hexp1]; rw [pow_add, mul_comm]
    have hζn1 : ζ ^ (n - 1) = ζ ^ (n - 2) * ζ := by
      nth_rw 1 [hexp2]; rw [pow_add, pow_one, mul_comm]
    have hderiv_eq : ι (n : ZMod p) * ζ ^ (n - 1) +
        ι (a : ZMod p) * ι ((n : ZMod p) - 1) * ζ ^ (n - 2) + ι (b : ZMod p) =
        ζ ^ (n - 2) * (ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1)) +
          ι (b : ZMod p) := by
      rw [hζn1]; ring
    have hident : (ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
        (ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (b : ZMod p) * ζ + ι (c : ZMod p)) =
        (ζ ^ 2 + ι (a : ZMod p) * ζ) *
          (ζ ^ (n - 2) * (ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1)) +
            ι (b : ZMod p)) -
          d_val * (ζ ^ 2 + q₁ * ζ + q₀) := by
      have hq1_mul : d_val * q₁ = ι ((a : ZMod p) * (b : ZMod p) -
          ((n : ZMod p) - 1) * (a : ZMod p) * (b : ZMod p) - (c : ZMod p) * (n : ZMod p)) := by
        dsimp [q₁]; rw [← mul_assoc, mul_inv_cancel₀ hd_val_nz, one_mul]
      have hq0_mul : d_val * q₀ = -ι (((n : ZMod p) - 1) * (a : ZMod p) * (c : ZMod p)) := by
        dsimp [q₀]; rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hd_val_nz, one_mul]
      have hd_expand : d_val = ι (b : ZMod p) - ι (n : ZMod p) * ι (b : ZMod p) := by
        dsimp [d_val]; rw [map_sub, map_mul]
      have hq1_expand : d_val * q₁ = ι (a : ZMod p) * ι (b : ZMod p) -
          ι ((n : ZMod p) - 1) * ι (a : ZMod p) * ι (b : ZMod p) -
          ι (c : ZMod p) * ι (n : ZMod p) := by
        rw [hq1_mul]; simp only [map_sub, map_mul]
      have hq0_expand : d_val * q₀ =
          -(ι ((n : ZMod p) - 1) * ι (a : ZMod p) * ι (c : ZMod p)) := by
        rw [hq0_mul]; simp only [map_mul]
      rw [mul_add d_val, mul_add d_val, ← mul_assoc d_val q₁ ζ,
        hq1_expand, hq0_expand, hd_expand, hζn, hζn1]
      ring
    constructor
    · rintro ⟨hf0, hdf0⟩
      rw [hderiv_eq] at hdf0
      have hL_nz : ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1) ≠ 0 := by
        intro hL0
        rw [hL0, mul_zero, zero_add] at hdf0
        exact hb_nz hdf0
      have hquad : ζ ^ 2 + q₁ * ζ + q₀ = 0 := by
        have hmul : d_val * (ζ ^ 2 + q₁ * ζ + q₀) = 0 := by
          have h1 := hident
          rw [hf0, mul_zero, hdf0, mul_zero, zero_sub] at h1
          exact neg_eq_zero.mp h1.symm
        exact (mul_eq_zero.mp hmul).resolve_left hd_val_nz
      exact ⟨hquad, hdf0⟩
    · rintro ⟨hquad, hdf0⟩
      have hL_nz : ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1) ≠ 0 := by
        intro hL0
        rw [hL0, mul_zero, zero_add] at hdf0
        exact hb_nz hdf0
      refine ⟨?_, by rwa [hderiv_eq]⟩
      have hmul : (ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
          (ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (b : ZMod p) * ζ + ι (c : ZMod p)) = 0 := by
        rw [hident, hdf0, hquad, mul_zero, mul_zero, sub_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hL_nz
  exact ⟨fun h h1 h2 ↦ h (hrep.mpr ⟨h1, h2⟩).1 (hrep.mpr ⟨h1, h2⟩).2,
    fun h hf0 hdf0 ↦ h (hrep.mp ⟨hf0, hdf0⟩).1 (hrep.mp ⟨hf0, hdf0⟩).2⟩

/-- **Theorem 1.2, Case (6)(II)(i):** when `p = 2`, `2 ∤ abc`, and `n` is even (`4 < n`),
`2 ∤ [𝓞 K : ℤ[θ]]` if and only if
`¬ (X + 1 ∣ (dedekindCofactor (minpoly ℤ θ.1) 2).map (Int.castRingHom (ZMod 2)))`. -/
theorem prime_not_dvd_index_quadrinomial_case6_even_sub1 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c)
    (hpabc : ¬ (2 : ℤ) ∣ (a * b * c)) (hn_even : Even n) :
    ¬ 2 ∣ θ.index ↔
      ¬ (X + 1 ∣ (dedekindCofactor (minpoly ℤ θ.1) 2).map (Int.castRingHom (ZMod 2))) := by
  have hpa : ¬ (2 : ℤ) ∣ a := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hpb : ¬ (2 : ℤ) ∣ b := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  have hpc : ¬ (2 : ℤ) ∣ c := fun h ↦ hpabc (dvd_mul_of_dvd_right h (a * b))
  have ha1 : (a : ZMod 2) = 1 :=
    (zmod2_eq_zero_or_one (a : ZMod 2)).resolve_left
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hpa)
  have hb1 : (b : ZMod 2) = 1 :=
    (zmod2_eq_zero_or_one (b : ZMod 2)).resolve_left
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hpb)
  have hc1 : (c : ZMod 2) = 1 :=
    (zmod2_eq_zero_or_one (c : ZMod 2)).resolve_left
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hpc)
  have hn0 : (n : ZMod 2) = 0 := by
    obtain ⟨m, rfl⟩ := hn_even
    push_cast
    exact CharTwo.add_self_eq_zero (m : ZMod 2)
  let φ2 := Int.castRingHom (ZMod 2)
  let ι := algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))
  let M_bar := (dedekindCofactor (minpoly ℤ θ.1) 2).map φ2
  have hfBar_eq : (minpoly ℤ θ.1).map φ2 = X ^ n + X ^ (n - 1) + X + 1 := by
    rw [hmin, map_quadrinomial, ha1, hb1, hc1, C_1, one_mul, one_mul]
  have hdfBar_eq : derivative ((minpoly ℤ θ.1).map φ2) = X ^ (n - 2) + 1 := by
    rw [hmin, map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n),
      hn0, ha1, hb1, C_0, zero_mul, zero_add, zero_sub, one_mul, map_neg, map_one,
      CharTwo.neg_eq, one_mul]
  refine (not_dvd_index_iff_forall_repeated_root θ (p := 2)).trans ?_
  have hrep : ∀ ζ : AlgebraicClosure (ZMod 2),
      (aeval ζ ((minpoly ℤ θ.1).map φ2) = 0 ∧
        aeval ζ (derivative ((minpoly ℤ θ.1).map φ2)) = 0) ↔ ζ = 1 := by
    intro ζ
    rw [hdfBar_eq, hfBar_eq]
    simp only [map_add, map_pow, aeval_X, map_one]
    have hexp : n = 2 + (n - 2) := by omega
    have hexp1 : n - 1 = 1 + (n - 2) := by omega
    constructor
    · rintro ⟨hf0, hdf0⟩
      have hζ_pow : ζ ^ (n - 2) = 1 := by
        rw [← CharTwo.add_eq_zero]
        exact hdf0
      have hζ_sq : ζ ^ 2 + 1 = 0 := by
        have h1 : ζ ^ n = ζ ^ (n - 2) * ζ ^ 2 := by nth_rw 1 [hexp]; rw [pow_add, mul_comm]
        have h2 : ζ ^ (n - 1) = ζ ^ (n - 2) * ζ := by
          nth_rw 1 [hexp1]; rw [pow_add, pow_one, mul_comm]
        rw [h1, h2, hζ_pow, one_mul, one_mul] at hf0
        calc
          ζ ^ 2 + 1 = ζ ^ 2 + (ζ + ζ) + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = ζ ^ 2 + ζ + ζ + 1 := by ring
          _ = 0 := hf0
      have hsq1 : (ζ + 1) ^ 2 = 0 := by
        rw [add_pow_char, one_pow]
        exact hζ_sq
      have hζ1 : ζ + 1 = 0 := (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hsq1
      rwa [CharTwo.add_eq_zero] at hζ1
    · rintro rfl
      simp only [one_pow]
      refine ⟨?_, CharTwo.add_self_eq_zero 1⟩
      calc
        (1 : AlgebraicClosure (ZMod 2)) + 1 + 1 + 1
          = (1 + 1) + (1 + 1) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero]
  have hX1_eq : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
    rw [C_1, CharTwo.sub_eq_add]
  rw [hX1_eq, not_dvd_X_sub_C_iff_aeval_ne_zero]
  change (∀ ζ : AlgebraicClosure (ZMod 2),
      aeval ζ ((minpoly ℤ θ.1).map φ2) = 0 →
        aeval ζ (derivative ((minpoly ℤ θ.1).map φ2)) = 0 → aeval ζ M_bar ≠ 0) ↔
    aeval (ι 1) M_bar ≠ 0
  rw [map_one]
  exact ⟨fun h ↦ h 1 ((hrep 1).mpr rfl).1 ((hrep 1).mpr rfl).2,
    fun h ζ hf0 hdf0 ↦ (hrep ζ).mp ⟨hf0, hdf0⟩ ▸ h⟩

/-- **Theorem 1.2, Case (6)(II)(ii):** when `p = 2`, `2 ∤ abc`, and `n` is odd (`4 < n`),
`2 ∤ [𝓞 K : ℤ[θ]]` if and only if `(2 ∣ (b + 1) / 2 ↔ ¬ 2 ∣ (a + c) / 2)`. -/
theorem prime_not_dvd_index_quadrinomial_case6_even_sub2 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c)
    (hpabc : ¬ (2 : ℤ) ∣ (a * b * c)) (hn_odd : Odd n) :
    ¬ 2 ∣ θ.index ↔ ((2 : ℤ) ∣ ((b + 1) / 2) ↔ ¬ (2 : ℤ) ∣ ((a + c) / 2)) := by
  have hpa : ¬ (2 : ℤ) ∣ a := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hpb : ¬ (2 : ℤ) ∣ b := fun h ↦ hpabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  have hpc : ¬ (2 : ℤ) ∣ c := fun h ↦ hpabc (dvd_mul_of_dvd_right h (a * b))
  have ha_odd : Odd a := Int.not_even_iff_odd.mp fun he ↦ hpa (even_iff_two_dvd.mp he)
  have hb_odd : Odd b := Int.not_even_iff_odd.mp fun he ↦ hpb (even_iff_two_dvd.mp he)
  have hc_odd : Odd c := Int.not_even_iff_odd.mp fun he ↦ hpc (even_iff_two_dvd.mp he)
  have hb1_dvd : (2 : ℤ) ∣ (b + 1) := by
    obtain ⟨m, rfl⟩ := hb_odd
    exact ⟨m + 1, by ring⟩
  have hac_dvd : (2 : ℤ) ∣ (a + c) := by
    obtain ⟨m₁, rfl⟩ := ha_odd
    obtain ⟨m₂, rfl⟩ := hc_odd
    exact ⟨m₁ + m₂ + 1, by ring⟩
  let v₁ : ℤ := (b + 1) / 2
  let v₀ : ℤ := (a + c) / 2
  have hv₁_eq : b + 1 = 2 * v₁ := (Int.mul_ediv_cancel' hb1_dvd).symm
  have hv₀_eq : a + c = 2 * v₀ := (Int.mul_ediv_cancel' hac_dvd).symm
  have h2_n1 : 2 ∣ (n - 1) := by
    obtain ⟨m, rfl⟩ := hn_odd
    exact ⟨m, by omega⟩
  have hn1_ne : n - 1 ≠ 0 := by omega
  let r₁ : ℕ := (n - 1).factorization 2
  have hr₁ : 1 ≤ r₁ := Nat.prime_two.factorization_pos_of_dvd hn1_ne h2_n1
  have he : 2 ≤ 2 ^ r₁ := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by omega) hr₁
  let k₁ : ℕ := (n - 1) / 2 ^ r₁
  have hk₁_mul : 2 ^ r₁ * k₁ = n - 1 := Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2
  have hk₁_ndvd : ¬ 2 ∣ k₁ := Nat.not_dvd_ordCompl Nat.prime_two hn1_ne
  have hk₁_pos : 1 ≤ k₁ := Nat.ordCompl_pos 2 hn1_ne
  let L_int : ℤ[X] := X + C a
  let G_int : ℤ[X] := X ^ k₁ + C 1
  have hL_mon : L_int.Monic := monic_X_add_C a
  have hG_mon : G_int.Monic := monic_X_pow_add_C 1 (by omega : k₁ ≠ 0)
  have hL_deg : L_int.natDegree ≤ 1 := by dsimp [L_int]; rw [natDegree_X_add_C]
  let φ2 := Int.castRingHom (ZMod 2)
  have hG_sep : (G_int.map φ2).Separable := by
    have hmap : G_int.map φ2 = X ^ k₁ + C (1 : ZMod 2) := by simp [G_int, φ2]
    rw [hmap]
    exact separable_X_pow_add_C hk₁_ndvd one_ne_zero
  obtain ⟨W, hW⟩ := exists_sub_C_pow_prime_pow G_int 1 Nat.prime_two r₁
  have hG_sub : G_int - C 1 = X ^ k₁ := by simp [G_int]
  have hXk_pow : (X ^ k₁ : ℤ[X]) ^ (2 ^ r₁) = X ^ (n - 1) := by
    rw [← pow_mul, mul_comm, hk₁_mul]
  have hneg1_pow : (-1 : ℤ) ^ (2 ^ r₁) = 1 := by
    have hexp : 2 ^ r₁ = 2 * 2 ^ (r₁ - 1) := by
      have h1 : r₁ = 1 + (r₁ - 1) := by omega
      nth_rw 1 [h1]; rw [pow_add, pow_one]
    rw [hexp, pow_mul]
    norm_num
  let H : ℤ[X] := L_int * G_int * W + C v₁ * X + C v₀
  have hH : C (2 : ℤ) * H = minpoly ℤ θ.1 - L_int * G_int ^ (2 ^ r₁) := by
    rw [hG_sub, hXk_pow, hneg1_pow, C_1] at hW
    have hexp : n = 1 + (n - 1) := by omega
    have hXn : (X : ℤ[X]) ^ n + C a * X ^ (n - 1) = (X + C a) * X ^ (n - 1) := by
      nth_rw 1 [hexp]; rw [pow_add, pow_one]; ring
    have hW' : (X + C a) * X ^ (n - 1) =
        (X + C a) * G_int ^ (2 ^ r₁) + C (2 : ℤ) * (L_int * G_int * W) + (X + C a) := by
      dsimp [L_int]
      linear_combination (X + C a) * hW
    have hv₁_C : C b + 1 = C (2 : ℤ) * C v₁ := by rw [← C_1, ← C_add, ← C_mul, ← hv₁_eq]
    have hv₀_C : C c + C a = C (2 : ℤ) * C v₀ := by rw [← C_add, ← C_mul, ← hv₀_eq, add_comm]
    rw [hmin, quadrinomial_def, hXn, hW']
    dsimp [H, L_int]
    calc
      C (2 : ℤ) * ((X + C a) * G_int * W + C v₁ * X + C v₀)
        = C (2 : ℤ) * ((X + C a) * G_int * W) + (C (2 : ℤ) * C v₁) * X + C (2 : ℤ) * C v₀ := by
          ring
      _ = C (2 : ℤ) * ((X + C a) * G_int * W) + (C b + 1) * X + (C c + C a) := by
        rw [hv₁_C, hv₀_C]
      _ = (X + C a) * G_int ^ (2 ^ r₁) + C (2 : ℤ) * ((X + C a) * G_int * W) + (X + C a) +
            C b * X + C c - (X + C a) * G_int ^ (2 ^ r₁) := by ring
  refine (not_dvd_index_iff_forall_root_of_separable_pow θ he L_int G_int H hL_mon hG_mon
    hL_deg hG_sep hH).trans ?_
  have hH_eval : ∀ ζ : AlgebraicClosure (ZMod 2),
      aeval ζ (G_int.map φ2) = 0 →
        aeval ζ (H.map φ2) =
          (v₁ : AlgebraicClosure (ZMod 2)) * ζ + (v₀ : AlgebraicClosure (ZMod 2)) := by
    intro ζ hG0
    have hmap : H.map φ2 = L_int.map φ2 * G_int.map φ2 * W.map φ2 +
        C (v₁ : ZMod 2) * X + C (v₀ : ZMod 2) := by simp [H, φ2]
    rw [hmap]
    simp [hG0]
  have hG_one : aeval (1 : AlgebraicClosure (ZMod 2)) (G_int.map φ2) = 0 := by
    have hmap : G_int.map φ2 = X ^ k₁ + 1 := by simp [G_int, φ2]
    rw [hmap]
    simp only [map_add, map_pow, aeval_X, map_one, one_pow]
    exact CharTwo.add_self_eq_zero 1
  have hG_ne_zero : ∀ ζ : AlgebraicClosure (ZMod 2), aeval ζ (G_int.map φ2) = 0 → ζ ≠ 0 := by
    intro ζ hζ h0
    subst h0
    have hmap : G_int.map φ2 = X ^ k₁ + 1 := by simp [G_int, φ2]
    rw [hmap] at hζ
    simp only [map_add, map_pow, aeval_X, map_one, zero_pow (by omega : k₁ ≠ 0), zero_add] at hζ
    exact one_ne_zero hζ
  have hv₁_iff : (2 : ℤ) ∣ v₁ ↔ (v₁ : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd v₁ 2).symm
  have hv₀_iff : (2 : ℤ) ∣ v₀ ↔ (v₀ : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd v₀ 2).symm
  dsimp [v₁, v₀] at hv₁_iff hv₀_iff ⊢
  rw [hv₁_iff, hv₀_iff]
  change (∀ ζ : AlgebraicClosure (ZMod 2), aeval ζ (G_int.map φ2) = 0 → aeval ζ (H.map φ2) ≠ 0) ↔
    ((v₁ : ZMod 2) = 0 ↔ ¬ (v₀ : ZMod 2) = 0)
  rcases zmod2_eq_zero_or_one (v₁ : ZMod 2) with hv₁_val | hv₁_val <;>
    rcases zmod2_eq_zero_or_one (v₀ : ZMod 2) with hv₀_val | hv₀_val
  · have hiff : ((0 : ZMod 2) = 0 ↔ ¬ (0 : ZMod 2) = 0) ↔ False := by decide
    rw [hv₁_val, hv₀_val, hiff, iff_false, not_forall]
    simp only [not_imp, not_not]
    refine ⟨1, hG_one, ?_⟩
    rw [hH_eval 1 hG_one]
    simp [← map_intCast (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))), hv₁_val, hv₀_val]
  · have hiff : ((0 : ZMod 2) = 0 ↔ ¬ (1 : ZMod 2) = 0) ↔ True := by decide
    rw [hv₁_val, hv₀_val, hiff, iff_true]
    intro ζ hζ
    rw [hH_eval ζ hζ]
    simp [← map_intCast (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))), hv₁_val, hv₀_val]
  · have hiff : ((1 : ZMod 2) = 0 ↔ ¬ (0 : ZMod 2) = 0) ↔ True := by decide
    rw [hv₁_val, hv₀_val, hiff, iff_true]
    intro ζ hζ
    rw [hH_eval ζ hζ]
    simp only [← map_intCast (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))), hv₁_val, hv₀_val,
      map_one, map_zero, one_mul, add_zero]
    exact hG_ne_zero ζ hζ
  · have hiff : ((1 : ZMod 2) = 0 ↔ ¬ (1 : ZMod 2) = 0) ↔ False := by decide
    rw [hv₁_val, hv₀_val, hiff, iff_false, not_forall]
    simp only [not_imp, not_not]
    refine ⟨1, hG_one, ?_⟩
    rw [hH_eval 1 hG_one]
    simp only [← map_intCast (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))), hv₁_val, hv₀_val,
      map_one, one_mul]
    exact CharTwo.add_self_eq_zero 1

end Papers.arxiv_2408_14524
