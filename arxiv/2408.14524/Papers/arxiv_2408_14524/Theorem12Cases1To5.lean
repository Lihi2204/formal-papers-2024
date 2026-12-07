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
# Cases (1)–(5) of Theorem 1.2 for Quadrinomials

This module proves the exact index non-divisibility equivalences for Cases (1)–(5) of
Theorem 1.2 of Chatterjee and Kumar (`arXiv:2408.14524v2`):

* Case (1) (`p ∣ a`, `p ∣ b`, `p ∣ c`): `prime_not_dvd_index_quadrinomial_case1`.
* Case (2) (`p ∣ a`, `p ∣ b`, `p ∤ c`): `prime_not_dvd_index_quadrinomial_case2`.
* Case (3) (`p ∤ a`, `p ∣ b`, `p ∣ c`, repaired): `prime_not_dvd_index_quadrinomial_case3`.
* Case (4) (`p ∤ ab`, `p ∣ c`): `prime_not_dvd_index_quadrinomial_case4`.
* Case (5) (`p ∤ ac`, `p ∣ b`): `prime_not_dvd_index_quadrinomial_case5`.

## Main declarations

* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case1`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case2`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case3`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case4`
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case5`

## Source correspondence

* Theorem 1.2 (`\label{th1}`, lines 163–180; proofs on lines 309–363).

## Formalization Notes

* Case (3) omits the extraneous condition $p^2 \nmid (ab - c)$ from `arXiv:2408.14524v2` line 169.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-- **Theorem 1.2, Case (1):** when `p ∣ a`, `p ∣ b`, and `p ∣ c` (`4 < n`),
`p ∤ [𝓞 K : ℤ[θ]]` if and only if `p^2 ∤ c`. -/
theorem prime_not_dvd_index_quadrinomial_case1 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpa : (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔ thm12Case1 c p := by
  have hn2 : 2 ≤ (minpoly ℤ θ.1).natDegree := by
    rw [hmin, natDegree_quadrinomial (by omega)]; omega
  have hdvd : ∀ i < (minpoly ℤ θ.1).natDegree, (p : ℤ) ∣ (minpoly ℤ θ.1).coeff i := by
    intro i hi
    rw [hmin, natDegree_quadrinomial (by omega)] at hi
    rw [hmin, quadrinomial_def]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, mul_ite, mul_one, mul_zero]
    rw [ite_eq_right (by omega : ¬ i = n), zero_add]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · split_ifs
      · exact hpa
      · exact dvd_zero _
    · split_ifs
      · exact hpb
      · exact dvd_zero _
    · split_ifs
      · exact hpc
      · exact dvd_zero _
  have hc0 : (minpoly ℤ θ.1).coeff 0 = c := by
    rw [hmin, coeff_quadrinomial_zero (by omega)]
  rw [not_dvd_index_iff_not_prime_sq_dvd_coeff_zero θ hn2 hdvd, hc0]
  rfl

/-- **Theorem 1.2, Case (2):** when `n^2 = a k` with `gcd(a, k) = 1`, `4 < n`, `p ∣ a`, `p ∣ b`,
and `p ∤ c`, `p ∤ [𝓞 K : ℤ[θ]]` if and only if `thm12Case2 n b c p`. -/
theorem prime_not_dvd_index_quadrinomial_case2 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n k : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    (hcop : Int.gcd a k = 1) {p : ℕ} [Fact p.Prime]
    (hpa : (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : ¬ (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔ thm12Case2 n b c p := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_nz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn_ne : n ≠ 0 := by omega
  have hpn : p ∣ n := by
    have hd : (p : ℤ) ∣ ((n ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, hsq]; exact dvd_mul_of_dvd_left hpa _
    exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hd)
  let r : ℕ := n.factorization p
  have hr : 1 ≤ r := hp.factorization_pos_of_dvd hn_ne hpn
  have he : 2 ≤ p ^ r := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  let m : ℕ := n / p ^ r
  have hm_mul : p ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn_ne
  have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hn_ne
  have ha2 : (p : ℤ) ^ 2 ∣ a :=
    int_prime_sq_dvd_of_sq_eq_mul_of_gcd_eq_one (by omega) hp hsq hcop hpa
  let a₂ : ℤ := a / (p : ℤ) ^ 2
  have ha_eq : a = (p : ℤ) * ((p : ℤ) * a₂) := by
    rw [← mul_assoc, ← sq, Int.mul_ediv_cancel' ha2]
  let b₁ : ℤ := b / (p : ℤ)
  have hb_eq : b = (p : ℤ) * b₁ := (Int.mul_ediv_cancel' hpb).symm
  let c₁ : ℤ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
  have hc_dvd : (p : ℤ) ∣ (c + (-c) ^ (p ^ r)) := int_dvd_add_neg_pow_prime_pow c hp r
  have hc_eq : c + (-c) ^ (p ^ r) = (p : ℤ) * c₁ := (Int.mul_ediv_cancel' hc_dvd).symm
  let G_int : ℤ[X] := X ^ m + C c
  have hG_mon : G_int.Monic := monic_X_pow_add_C c (by omega : m ≠ 0)
  let φp := Int.castRingHom (ZMod p)
  have hc_zmod : (c : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hpc
  have hG_sep : (G_int.map φp).Separable := by
    have hmap : G_int.map φp = X ^ m + C (c : ZMod p) := by simp [G_int, φp]
    rw [hmap]
    exact separable_X_pow_add_C hm_ndvd hc_zmod
  obtain ⟨W, hW⟩ := exists_sub_C_pow_prime_pow G_int c hp r
  have hG_sub : G_int - C c = X ^ m := by simp [G_int]
  have hXm_pow : (X ^ m : ℤ[X]) ^ (p ^ r) = X ^ n := by
    rw [← pow_mul, mul_comm, hm_mul]
  let H : ℤ[X] := G_int * W + C ((p : ℤ) * a₂) * X ^ (n - 1) + C b₁ * X + C c₁
  have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - 1 * G_int ^ (p ^ r) := by
    rw [hG_sub, hXm_pow] at hW
    rw [hmin, one_mul, quadrinomial_def, hW]
    have ha_C : C a = C (p : ℤ) * C ((p : ℤ) * a₂) := by rw [← C_mul, ← ha_eq]
    have hb_C : C b = C (p : ℤ) * C b₁ := by rw [← C_mul, ← hb_eq]
    have hc_C : C c + C ((-c) ^ (p ^ r)) = C (p : ℤ) * C c₁ := by rw [← C_add, ← C_mul, ← hc_eq]
    dsimp [H]
    calc
      C (p : ℤ) * (G_int * W + C ((p : ℤ) * a₂) * X ^ (n - 1) + C b₁ * X + C c₁)
        = C (p : ℤ) * G_int * W + (C (p : ℤ) * C ((p : ℤ) * a₂)) * X ^ (n - 1) +
            (C (p : ℤ) * C b₁) * X + C (p : ℤ) * C c₁ := by ring
      _ = C (p : ℤ) * G_int * W + C a * X ^ (n - 1) + C b * X + (C c + C ((-c) ^ (p ^ r))) := by
        rw [ha_C, hb_C, hc_C]
      _ = (G_int ^ (p ^ r) + C (p : ℤ) * G_int * W + C ((-c) ^ (p ^ r))) +
            C a * X ^ (n - 1) + C b * X + C c - G_int ^ (p ^ r) := by ring
  refine (not_dvd_index_iff_forall_root_of_separable_pow θ he 1 G_int H monic_one hG_mon
    (by simp) hG_sep hH).trans ?_
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hH_eval : ∀ ζ : AlgebraicClosure (ZMod p),
      aeval ζ (G_int.map φp) = 0 →
        aeval ζ (H.map φp) =
          (b₁ : AlgebraicClosure (ZMod p)) * ζ + (c₁ : AlgebraicClosure (ZMod p)) := by
    intro ζ hG0
    have hCp : ((C (p : ℤ) : ℤ[X]).map φp) = 0 := by
      rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, CharP.cast_eq_zero, C_0]
    have hmap : H.map φp = G_int.map φp * W.map φp +
        (C (p : ℤ)).map φp * C (a₂ : ZMod p) * X ^ (n - 1) +
        C (b₁ : ZMod p) * X + C (c₁ : ZMod p) := by
      simp [H, φp]
    rw [hmap, hCp, zero_mul, zero_mul, add_zero]
    simp [hG0]
  have hG_root_iff : ∀ ζ : AlgebraicClosure (ZMod p),
      aeval ζ (G_int.map φp) = 0 ↔ ζ ^ n + (c : AlgebraicClosure (ZMod p)) = 0 := by
    intro ζ
    have hmap : G_int.map φp = X ^ m + C (c : ZMod p) := by simp [G_int, φp]
    rw [hmap, map_add, map_pow, aeval_X, aeval_C, map_intCast]
    have hpow_iff : ζ ^ m + (c : AlgebraicClosure (ZMod p)) = 0 ↔
        (ζ ^ m + (c : AlgebraicClosure (ZMod p))) ^ (p ^ r) = 0 := by
      exact ⟨fun h ↦ by rw [h, zero_pow (pow_ne_zero r hp.ne_zero)], eq_zero_of_pow_eq_zero⟩
    rw [hpow_iff, add_pow_char_pow, ← pow_mul, mul_comm, hm_mul,
      ← map_intCast ι c, algClosure_zmod_pow_prime_pow]
  have hexists_root : ∃ ζ : AlgebraicClosure (ZMod p), aeval ζ (G_int.map φp) = 0 := by
    have hdeg : (G_int.map φp).degree ≠ 0 := by
      rw [hG_mon.degree_map]
      dsimp [G_int]
      rw [degree_X_pow_add_C (by omega : 0 < m)]
      exact Nat.cast_ne_zero.mpr (by omega : m ≠ 0)
    exact IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) (G_int.map φp) hdeg
  have hb2_iff : (p : ℤ) ^ 2 ∣ b ↔ (p : ℤ) ∣ b₁ := by
    conv_lhs => rw [hb_eq, sq]
    exact mul_dvd_mul_iff_left hp_nz
  rw [thm12Case2_def]
  dsimp only
  change (∀ ζ : AlgebraicClosure (ZMod p), aeval ζ (G_int.map φp) = 0 → aeval ζ (H.map φp) ≠ 0) ↔
    (((p : ℤ) ^ 2 ∣ b ∧ ¬ (p : ℤ) ∣ c₁) ∨ ¬ (p : ℤ) ∣ (b₁ * ((-c₁) ^ n + c * b₁ ^ n)))
  by_cases hb1 : (p : ℤ) ∣ b₁
  · have hb1_zero : (b₁ : AlgebraicClosure (ZMod p)) = 0 :=
      (intCast_algClosure_eq_zero_iff b₁).mpr hb1
    have hdvd_prod : (p : ℤ) ∣ (b₁ * ((-c₁) ^ n + c * b₁ ^ n)) := dvd_mul_of_dvd_left hb1 _
    rw [hb2_iff]
    by_cases hc1 : (p : ℤ) ∣ c₁
    · have hc1_zero : (c₁ : AlgebraicClosure (ZMod p)) = 0 :=
        (intCast_algClosure_eq_zero_iff c₁).mpr hc1
      constructor
      · intro hall
        obtain ⟨ζ, hζ⟩ := hexists_root
        exfalso
        apply hall ζ hζ
        rw [hH_eval ζ hζ, hb1_zero, hc1_zero, zero_mul, add_zero]
      · rintro (⟨_, hnc1⟩ | hnp)
        · exact False.elim (hnc1 hc1)
        · exact False.elim (hnp hdvd_prod)
    · have hc1_nz : (c₁ : AlgebraicClosure (ZMod p)) ≠ 0 :=
        mt (intCast_algClosure_eq_zero_iff c₁).mp hc1
      refine ⟨fun _ ↦ Or.inl ⟨hb1, hc1⟩, fun _ ζ hζ ↦ ?_⟩
      rw [hH_eval ζ hζ, hb1_zero, zero_mul, zero_add]
      exact hc1_nz
  · have hb1_nz : (b₁ : AlgebraicClosure (ZMod p)) ≠ 0 :=
      mt (intCast_algClosure_eq_zero_iff b₁).mp hb1
    rw [hb2_iff, hp_int.dvd_mul]
    simp only [hb1, false_and, false_or]
    let ζ₀ : AlgebraicClosure (ZMod p) :=
      -(c₁ : AlgebraicClosure (ZMod p)) / (b₁ : AlgebraicClosure (ZMod p))
    have hlin_zero : ∀ ζ : AlgebraicClosure (ZMod p),
        (b₁ : AlgebraicClosure (ZMod p)) * ζ + (c₁ : AlgebraicClosure (ZMod p)) = 0 ↔
          ζ = ζ₀ := by
      intro ζ
      dsimp [ζ₀]
      constructor
      · intro h
        rw [eq_div_iff hb1_nz]
        linear_combination h
      · rintro rfl
        rw [mul_div_cancel₀ _ hb1_nz, neg_add_cancel]
    have hζ₀_root : ζ₀ ^ n + (c : AlgebraicClosure (ZMod p)) = 0 ↔
        (p : ℤ) ∣ ((-c₁) ^ n + c * b₁ ^ n) := by
      have hbpow_nz : (b₁ : AlgebraicClosure (ZMod p)) ^ n ≠ 0 := pow_ne_zero n hb1_nz
      have hcalc : (b₁ : AlgebraicClosure (ZMod p)) ^ n *
          (ζ₀ ^ n + (c : AlgebraicClosure (ZMod p))) =
            (((-c₁) ^ n + c * b₁ ^ n : ℤ) : AlgebraicClosure (ZMod p)) := by
        dsimp [ζ₀]
        rw [div_pow, mul_add, mul_div_cancel₀ _ hbpow_nz]
        push_cast
        ring
      rw [← intCast_algClosure_eq_zero_iff, ← hcalc, mul_eq_zero]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hbpow_nz⟩
    constructor
    · intro hall hdvd
      have hGζ₀ : aeval ζ₀ (G_int.map φp) = 0 := (hG_root_iff ζ₀).mpr (hζ₀_root.mpr hdvd)
      apply hall ζ₀ hGζ₀
      rw [hH_eval ζ₀ hGζ₀, (hlin_zero ζ₀).mpr rfl]
    · intro hndvd ζ hζ hH0
      rw [hH_eval ζ hζ, hlin_zero ζ] at hH0
      subst hH0
      exact hndvd (hζ₀_root.mp ((hG_root_iff ζ₀).mp hζ))

/-- **Theorem 1.2, Case (3) (repaired):** when `p ∤ a`, `p ∣ b`, and `p ∣ c` (`4 < n`),
`p ∤ [𝓞 K : ℤ[θ]]` if and only if `p^2 ∤ c`. -/
theorem prime_not_dvd_index_quadrinomial_case3 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpa : ¬ (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔ thm12Case3 c p :=
  not_dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c θ (by omega) hmin hpa hpb hpc

/-- **Theorem 1.2, Case (4):** when `p ∤ ab` and `p ∣ c` (`4 < n`), `p ∤ [𝓞 K : ℤ[θ]]` if and
only if
`thm12Case4 n a b p ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p)))`. -/
theorem prime_not_dvd_index_quadrinomial_case4 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpab : ¬ (p : ℤ) ∣ (a * b)) (hpc : (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔
      thm12Case4 n a b p ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ hpab (dvd_mul_of_dvd_left h b)
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ hpab (dvd_mul_of_dvd_right h a)
  let φp := Int.castRingHom (ZMod p)
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let M_bar := (dedekindCofactor (minpoly ℤ θ.1) p).map φp
  have ha_nz : ι (a : ZMod p) ≠ 0 := by
    rw [map_ne_zero_iff _ (RingHom.injective _)]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hpa
  have hb_nz : ι (b : ZMod p) ≠ 0 := by
    rw [map_ne_zero_iff _ (RingHom.injective _)]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hpb
  have hc0 : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc
  have hfBar_eq : (minpoly ℤ θ.1).map φp =
      X ^ n + C (a : ZMod p) * X ^ (n - 1) + C (b : ZMod p) * X := by
    rw [hmin, map_quadrinomial, hc0, C_0, add_zero]
  have hdfBar_eq : derivative ((minpoly ℤ θ.1).map φp) =
      C (n : ZMod p) * X ^ (n - 1) + C ((a : ZMod p) * ((n : ZMod p) - 1)) * X ^ (n - 2) +
        C (b : ZMod p) := by
    rw [hmin, map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n), C_mul]
  refine (not_dvd_index_iff_forall_repeated_root θ (p := p)).trans ?_
  rw [thm12Case4_def]
  dsimp only
  change (∀ ζ : AlgebraicClosure (ZMod p),
      aeval ζ ((minpoly ℤ θ.1).map φp) = 0 →
        aeval ζ (derivative ((minpoly ℤ θ.1).map φp)) = 0 → aeval ζ M_bar ≠ 0) ↔ _
  by_cases hpn1 : (p : ℤ) ∣ ((n : ℤ) - 1)
  · simp only [hpn1, true_or, iff_true]
    intro ζ hf0 hdf0
    have hn1_zero : ((n : ZMod p) - 1) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - 1) p).mpr hpn1
    have hn_one : (n : ZMod p) = 1 := sub_eq_zero.mp hn1_zero
    rw [hfBar_eq] at hf0
    rw [hdfBar_eq, hn1_zero, hn_one, mul_zero, C_0, zero_mul, add_zero, C_1, one_mul] at hdf0
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hf0 hdf0
    have hζ_pow : ζ ^ (n - 1) = -ι (b : ZMod p) := eq_neg_of_add_eq_zero_left hdf0
    have hexp : n = 1 + (n - 1) := by omega
    have hζn : ζ ^ n = ζ * ζ ^ (n - 1) := by nth_rw 1 [hexp]; rw [pow_add, pow_one]
    rw [hζn, hζ_pow] at hf0
    have hcontra : ι (a : ZMod p) * ι (b : ZMod p) = 0 := by linear_combination -hf0
    exact False.elim (mul_ne_zero ha_nz hb_nz hcontra)
  · have hn1_zmod_nz : ((n : ZMod p) - 1) ≠ 0 := by
      intro h0
      apply hpn1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h0
    have hn1_nz : ι ((n : ZMod p) - 1) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hn1_zmod_nz
    let n₁ : ZMod p := -(((n : ZMod p) - 1)⁻¹ * (a : ZMod p) * ((n : ZMod p) - 2))
    have hrep_iff : ∀ ζ : AlgebraicClosure (ZMod p),
        (aeval ζ ((minpoly ℤ θ.1).map φp) = 0 ∧
          aeval ζ (derivative ((minpoly ℤ θ.1).map φp)) = 0) ↔
          (ζ = ι n₁ ∧
            (p : ℤ) ∣ (a * (-a * ((n : ℤ) - 2)) ^ (n - 2) + b * ((n : ℤ) - 1) ^ (n - 1))) := by
      intro ζ
      rw [hdfBar_eq, hfBar_eq]
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      have hexp1 : n = 1 + (n - 1) := by omega
      have hexp2 : n - 1 = 1 + (n - 2) := by omega
      have hζn : ζ ^ n = ζ * ζ ^ (n - 1) := by nth_rw 1 [hexp1]; rw [pow_add, pow_one]
      have hζn1 : ζ ^ (n - 1) = ζ * ζ ^ (n - 2) := by nth_rw 1 [hexp2]; rw [pow_add, pow_one]
      have hcast_n : ι (n : ZMod p) = ι ((n : ZMod p) - 1) + 1 := by
        rw [← map_one ι, ← map_add, sub_add_cancel]
      have hcast_a : ι (a : ZMod p) * ι ((n : ZMod p) - 1) =
          ι (a : ZMod p) * ι ((n : ZMod p) - 2) + ι (a : ZMod p) := by
        rw [← map_mul, ← map_mul, ← map_add]
        congr 1
        ring
      have halg_val : (ι n₁) ^ (n - 1) + ι (a : ZMod p) * (ι n₁) ^ (n - 2) + ι (b : ZMod p) = 0 ↔
          (p : ℤ) ∣ (a * (-a * ((n : ℤ) - 2)) ^ (n - 2) + b * ((n : ℤ) - 1) ^ (n - 1)) := by
        have hu_pow_nz : (ι ((n : ZMod p) - 1)) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hn1_nz
        have hun₁ : ι ((n : ZMod p) - 1) * ι n₁ = -ι (a : ZMod p) * ι ((n : ZMod p) - 2) := by
          dsimp [n₁]
          rw [map_neg, map_mul, map_mul, map_inv₀]
          calc
            ι ((n : ZMod p) - 1) *
                -((ι ((n : ZMod p) - 1))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 2))
              = -(ι ((n : ZMod p) - 1) * (ι ((n : ZMod p) - 1))⁻¹) *
                  ι (a : ZMod p) * ι ((n : ZMod p) - 2) := by ring
            _ = -ι (a : ZMod p) * ι ((n : ZMod p) - 2) := by
              rw [mul_inv_cancel₀ hn1_nz]; ring
        have hident : (ι ((n : ZMod p) - 1)) ^ (n - 1) *
            ((ι n₁) ^ (n - 1) + ι (a : ZMod p) * (ι n₁) ^ (n - 2) + ι (b : ZMod p)) =
              (((a * (-a * ((n : ℤ) - 2)) ^ (n - 2) + b * ((n : ℤ) - 1) ^ (n - 1) : ℤ) :
                AlgebraicClosure (ZMod p))) := by
          have hun₁_pow : (ι ((n : ZMod p) - 1)) ^ (n - 1) * (ι n₁) ^ (n - 1) =
              (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 1) := by
            rw [← mul_pow, hun₁]
          have hun₁_pow2 : (ι ((n : ZMod p) - 1)) ^ (n - 1) * (ι (a : ZMod p) * (ι n₁) ^ (n - 2)) =
              ι (a : ZMod p) * ι ((n : ZMod p) - 1) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) := by
            nth_rw 1 [hexp2]
            rw [pow_add, pow_one]
            calc
              ι ((n : ZMod p) - 1) * (ι ((n : ZMod p) - 1)) ^ (n - 2) *
                  (ι (a : ZMod p) * (ι n₁) ^ (n - 2))
                = ι (a : ZMod p) * ι ((n : ZMod p) - 1) *
                    (ι ((n : ZMod p) - 1) * ι n₁) ^ (n - 2) := by rw [mul_pow]; ring
              _ = ι (a : ZMod p) * ι ((n : ZMod p) - 1) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) := by rw [hun₁]
          have hpow_split : (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 1) =
              (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) := by
            nth_rw 1 [hexp2]; rw [pow_add, pow_one]
          rw [mul_add, mul_add, hun₁_pow, hun₁_pow2, hpow_split]
          have hcomb : (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) +
              ι (a : ZMod p) * ι ((n : ZMod p) - 1) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) =
              ι (a : ZMod p) * (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) := by
            have hcoeff : (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) +
                ι (a : ZMod p) * ι ((n : ZMod p) - 1) = ι (a : ZMod p) := by
              rw [← map_neg, ← map_mul, ← map_mul, ← map_add]
              congr 1; ring
            calc
              (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) +
                  ι (a : ZMod p) * ι ((n : ZMod p) - 1) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2)
                = ((-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) +
                    ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) := by ring
              _ = ι (a : ZMod p) * (-ι (a : ZMod p) * ι ((n : ZMod p) - 2)) ^ (n - 2) := by
                rw [hcoeff]
          rw [hcomb]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_sub,
            Int.cast_one, Int.cast_ofNat, Int.cast_natCast, map_intCast, map_sub, map_one,
            map_ofNat, map_natCast]
          ring
        rw [← intCast_algClosure_eq_zero_iff, ← hident, mul_eq_zero]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hu_pow_nz⟩
      constructor
      · rintro ⟨hf0, hdf0⟩
        change ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (b : ZMod p) * ζ = 0 at hf0
        change ι (n : ZMod p) * ζ ^ (n - 1) +
            ι (a : ZMod p) * ι ((n : ZMod p) - 1) * ζ ^ (n - 2) + ι (b : ZMod p) = 0 at hdf0
        have hζ_nz : ζ ≠ 0 := by
          rintro rfl
          rw [zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n - 2 ≠ 0),
            mul_zero, mul_zero, add_zero, zero_add] at hdf0
          exact hb_nz hdf0
        have hquad : ζ ^ (n - 1) + ι (a : ZMod p) * ζ ^ (n - 2) + ι (b : ZMod p) = 0 := by
          have hmul : ζ * (ζ ^ (n - 1) + ι (a : ZMod p) * ζ ^ (n - 2) + ι (b : ZMod p)) = 0 := by
            calc
              ζ * (ζ ^ (n - 1) + ι (a : ZMod p) * ζ ^ (n - 2) + ι (b : ZMod p))
                = ζ * ζ ^ (n - 1) + ι (a : ZMod p) * (ζ * ζ ^ (n - 2)) + ι (b : ZMod p) * ζ := by
                  ring
              _ = ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (b : ZMod p) * ζ := by
                rw [← hζn, ← hζn1]
              _ = 0 := hf0
          exact (mul_eq_zero.mp hmul).resolve_left hζ_nz
        have hlin : ι ((n : ZMod p) - 1) * ζ +
            ι (a : ZMod p) * ι ((n : ZMod p) - 2) = 0 := by
          have hmul : ζ ^ (n - 2) *
              (ι ((n : ZMod p) - 1) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 2)) = 0 := by
            calc
              ζ ^ (n - 2) * (ι ((n : ZMod p) - 1) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 2))
                = (ι ((n : ZMod p) - 1) + 1) * (ζ * ζ ^ (n - 2)) +
                    (ι (a : ZMod p) * ι ((n : ZMod p) - 2) + ι (a : ZMod p)) * ζ ^ (n - 2) +
                    ι (b : ZMod p) -
                    (ζ ^ (n - 1) + ι (a : ZMod p) * ζ ^ (n - 2) + ι (b : ZMod p)) := by
                  rw [hζn1]; ring
              _ = ι (n : ZMod p) * ζ ^ (n - 1) +
                    ι (a : ZMod p) * ι ((n : ZMod p) - 1) * ζ ^ (n - 2) +
                    ι (b : ZMod p) -
                    (ζ ^ (n - 1) + ι (a : ZMod p) * ζ ^ (n - 2) + ι (b : ZMod p)) := by
                  rw [← hcast_n, ← hζn1, ← hcast_a]
              _ = 0 := by rw [hdf0, hquad, sub_zero]
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero (n - 2) hζ_nz)
        have hζ_eq : ζ = ι n₁ := by
          dsimp [n₁]
          rw [map_neg, map_mul, map_mul, map_inv₀]
          apply mul_left_cancel₀ hn1_nz
          calc
            ι ((n : ZMod p) - 1) * ζ = -(ι (a : ZMod p) * ι ((n : ZMod p) - 2)) :=
              eq_neg_of_add_eq_zero_left hlin
            _ = ι ((n : ZMod p) - 1) *
                -((ι ((n : ZMod p) - 1))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 2)) := by
              rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn1_nz, one_mul]
        exact ⟨hζ_eq, halg_val.mp (hζ_eq ▸ hquad)⟩
      · rintro ⟨rfl, hdvd⟩
        have hquad := halg_val.mpr hdvd
        have hlin : ι ((n : ZMod p) - 1) * ι n₁ + ι (a : ZMod p) * ι ((n : ZMod p) - 2) = 0 := by
          dsimp [n₁]
          rw [map_neg, map_mul, map_mul, map_inv₀]
          calc
            ι ((n : ZMod p) - 1) *
                -((ι ((n : ZMod p) - 1))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 2)) +
                ι (a : ZMod p) * ι ((n : ZMod p) - 2)
              = -(ι ((n : ZMod p) - 1) * (ι ((n : ZMod p) - 1))⁻¹) *
                  ι (a : ZMod p) * ι ((n : ZMod p) - 2) +
                  ι (a : ZMod p) * ι ((n : ZMod p) - 2) := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hn1_nz]; ring
        refine ⟨?_, ?_⟩
        · change (ι n₁) ^ n + ι (a : ZMod p) * (ι n₁) ^ (n - 1) + ι (b : ZMod p) * ι n₁ = 0
          calc
            (ι n₁) ^ n + ι (a : ZMod p) * (ι n₁) ^ (n - 1) + ι (b : ZMod p) * ι n₁
              = ι n₁ * (ι n₁) ^ (n - 1) + ι (a : ZMod p) * (ι n₁) ^ (n - 1) +
                  ι (b : ZMod p) * ι n₁ := by
                have h1 : (ι n₁) ^ n = ι n₁ * (ι n₁) ^ (n - 1) := by
                  nth_rw 1 [hexp1]; rw [pow_add, pow_one]
                rw [h1]
            _ = ι n₁ * ((ι n₁) ^ (n - 1) + ι (a : ZMod p) * (ι n₁) ^ (n - 2) + ι (b : ZMod p)) := by
              have h2 : (ι n₁) ^ (n - 1) = ι n₁ * (ι n₁) ^ (n - 2) := by
                nth_rw 1 [hexp2]; rw [pow_add, pow_one]
              nth_rw 2 [h2]; ring
            _ = 0 := by rw [hquad, mul_zero]
        · change ι (n : ZMod p) * (ι n₁) ^ (n - 1) +
              ι (a : ZMod p) * ι ((n : ZMod p) - 1) * (ι n₁) ^ (n - 2) + ι (b : ZMod p) = 0
          have h2 : (ι n₁) ^ (n - 1) = ι n₁ * (ι n₁) ^ (n - 2) := by
            nth_rw 1 [hexp2]; rw [pow_add, pow_one]
          rw [hcast_n, h2, hcast_a]
          calc
            (ι ((n : ZMod p) - 1) + 1) * (ι n₁ * (ι n₁) ^ (n - 2)) +
                (ι (a : ZMod p) * ι ((n : ZMod p) - 2) + ι (a : ZMod p)) * (ι n₁) ^ (n - 2) +
                ι (b : ZMod p)
              = (ι n₁) ^ (n - 2) *
                  (ι ((n : ZMod p) - 1) * ι n₁ + ι (a : ZMod p) * ι ((n : ZMod p) - 2)) +
                  ((ι n₁) ^ (n - 1) + ι (a : ZMod p) * (ι n₁) ^ (n - 2) + ι (b : ZMod p)) := by
                rw [h2]; ring
            _ = 0 := by rw [hlin, mul_zero, hquad, add_zero]
    rw [not_dvd_X_sub_C_iff_aeval_ne_zero]
    simp only [hpn1, false_or]
    constructor
    · intro hall
      by_cases hexpr : (p : ℤ) ∣ (a * (-a * ((n : ℤ) - 2)) ^ (n - 2) + b * ((n : ℤ) - 1) ^ (n - 1))
      · obtain ⟨hf0, hdf0⟩ := (hrep_iff (ι n₁)).mpr ⟨rfl, hexpr⟩
        exact Or.inr (hall (ι n₁) hf0 hdf0)
      · exact Or.inl hexpr
    · rintro (hexpr | hM) ζ hf0 hdf0
      · obtain ⟨_, hdvd⟩ := (hrep_iff ζ).mp ⟨hf0, hdf0⟩
        exact False.elim (hexpr hdvd)
      · obtain ⟨rfl, _⟩ := (hrep_iff ζ).mp ⟨hf0, hdf0⟩
        exact hM

/-- **Theorem 1.2, Case (5):** when `p ∤ ac` and `p ∣ b` (`4 < n`), `p ∤ [𝓞 K : ℤ[θ]]` if and
only if
`thm12Case5 n a c p ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p)))`. -/
theorem prime_not_dvd_index_quadrinomial_case5 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpac : ¬ (p : ℤ) ∣ (a * c)) (hpb : (p : ℤ) ∣ b) :
    ¬ p ∣ θ.index ↔
      thm12Case5 n a c p ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ hpac (dvd_mul_of_dvd_left h c)
  have hpc : ¬ (p : ℤ) ∣ c := fun h ↦ hpac (dvd_mul_of_dvd_right h a)
  let φp := Int.castRingHom (ZMod p)
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let M_bar := (dedekindCofactor (minpoly ℤ θ.1) p).map φp
  have ha_nz : ι (a : ZMod p) ≠ 0 := by
    rw [map_ne_zero_iff _ (RingHom.injective _)]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hpa
  have hc_nz : ι (c : ZMod p) ≠ 0 := by
    rw [map_ne_zero_iff _ (RingHom.injective _)]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hpc
  have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hpb
  have hfBar_eq : (minpoly ℤ θ.1).map φp =
      X ^ n + C (a : ZMod p) * X ^ (n - 1) + C (c : ZMod p) := by
    rw [hmin, map_quadrinomial, hb0, C_0, zero_mul, add_zero]
  have hdfBar_eq : derivative ((minpoly ℤ θ.1).map φp) =
      C (n : ZMod p) * X ^ (n - 1) + C ((a : ZMod p) * ((n : ZMod p) - 1)) * X ^ (n - 2) := by
    rw [hmin, map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n),
      hb0, C_0, add_zero, C_mul]
  refine (not_dvd_index_iff_forall_repeated_root θ (p := p)).trans ?_
  rw [thm12Case5_def]
  dsimp only
  change (∀ ζ : AlgebraicClosure (ZMod p),
      aeval ζ ((minpoly ℤ θ.1).map φp) = 0 →
        aeval ζ (derivative ((minpoly ℤ θ.1).map φp)) = 0 → aeval ζ M_bar ≠ 0) ↔ _
  by_cases hpn : (p : ℤ) ∣ (n : ℤ)
  · simp only [hpn, true_or, iff_true]
    intro ζ hf0 hdf0
    have hn_zero : (n : ZMod p) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mpr hpn
    have hζ_nz : ζ ≠ 0 := by
      rintro rfl
      rw [hfBar_eq] at hf0
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C,
        zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
        mul_zero, add_zero, zero_add] at hf0
      exact hc_nz hf0
    rw [hdfBar_eq, hn_zero, C_0, zero_mul, zero_add] at hdf0
    simp only [map_mul, map_pow, aeval_X, aeval_C, zero_sub, map_neg, mul_neg, mul_one] at hdf0
    have hcontra : ι (a : ZMod p) * ζ ^ (n - 2) = 0 := by linear_combination -hdf0
    exact False.elim (pow_ne_zero (n - 2) hζ_nz ((mul_eq_zero.mp hcontra).resolve_left ha_nz))
  · have hn_zmod_nz : (n : ZMod p) ≠ 0 := by
      intro h0
      apply hpn
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h0
    have hn_nz : ι (n : ZMod p) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hn_zmod_nz
    let n₂ : ZMod p := -((n : ZMod p)⁻¹ * (a : ZMod p) * ((n : ZMod p) - 1))
    have hrep_iff : ∀ ζ : AlgebraicClosure (ZMod p),
        (aeval ζ ((minpoly ℤ θ.1).map φp) = 0 ∧
          aeval ζ (derivative ((minpoly ℤ θ.1).map φp)) = 0) ↔
          (ζ = ι n₂ ∧
            (p : ℤ) ∣ (c * (n : ℤ) ^ n + a * (-a * ((n : ℤ) - 1)) ^ (n - 1))) := by
      intro ζ
      rw [hdfBar_eq, hfBar_eq]
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      have hexp1 : n = 1 + (n - 1) := by omega
      have hexp2 : n - 1 = 1 + (n - 2) := by omega
      have hζn1 : ζ ^ (n - 1) = ζ * ζ ^ (n - 2) := by nth_rw 1 [hexp2]; rw [pow_add, pow_one]
      have hpow_n : ∀ x : AlgebraicClosure (ZMod p), x ^ n = x * x ^ (n - 1) := by
        intro x
        conv_lhs => rw [hexp1]
        rw [pow_add, pow_one]
      have halg_val : (ι n₂) ^ n + ι (a : ZMod p) * (ι n₂) ^ (n - 1) + ι (c : ZMod p) = 0 ↔
          (p : ℤ) ∣ (c * (n : ℤ) ^ n + a * (-a * ((n : ℤ) - 1)) ^ (n - 1)) := by
        have hun_pow_nz : (ι (n : ZMod p)) ^ n ≠ 0 := pow_ne_zero n hn_nz
        have hun₂ : ι (n : ZMod p) * ι n₂ = -ι (a : ZMod p) * ι ((n : ZMod p) - 1) := by
          dsimp [n₂]
          rw [map_neg, map_mul, map_mul, map_inv₀]
          calc
            ι (n : ZMod p) * -((ι (n : ZMod p))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 1))
              = -(ι (n : ZMod p) * (ι (n : ZMod p))⁻¹) *
                  ι (a : ZMod p) * ι ((n : ZMod p) - 1) := by ring
            _ = -ι (a : ZMod p) * ι ((n : ZMod p) - 1) := by
              rw [mul_inv_cancel₀ hn_nz]; ring
        have hident : (ι (n : ZMod p)) ^ n *
            ((ι n₂) ^ n + ι (a : ZMod p) * (ι n₂) ^ (n - 1) + ι (c : ZMod p)) =
              (((c * (n : ℤ) ^ n + a * (-a * ((n : ℤ) - 1)) ^ (n - 1) : ℤ) :
                AlgebraicClosure (ZMod p))) := by
          have hun₂_pow : (ι (n : ZMod p)) ^ n * (ι n₂) ^ n =
              (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ n := by
            rw [← mul_pow, hun₂]
          have hun₂_pow1 : (ι (n : ZMod p)) ^ n * (ι (a : ZMod p) * (ι n₂) ^ (n - 1)) =
              ι (a : ZMod p) * ι (n : ZMod p) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) := by
            rw [hpow_n]
            calc
              ι (n : ZMod p) * (ι (n : ZMod p)) ^ (n - 1) * (ι (a : ZMod p) * (ι n₂) ^ (n - 1))
                = ι (a : ZMod p) * ι (n : ZMod p) * (ι (n : ZMod p) * ι n₂) ^ (n - 1) := by
                  rw [mul_pow]; ring
              _ = ι (a : ZMod p) * ι (n : ZMod p) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) := by rw [hun₂]
          have hpow_split : (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ n =
              (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) := by
            rw [hpow_n]
          rw [mul_add, mul_add, hun₂_pow, hun₂_pow1, hpow_split]
          have hcomb : (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) +
              ι (a : ZMod p) * ι (n : ZMod p) *
                (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) =
              ι (a : ZMod p) * (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) := by
            have hcoeff : (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) +
                ι (a : ZMod p) * ι (n : ZMod p) = ι (a : ZMod p) := by
              rw [← map_neg, ← map_mul, ← map_mul, ← map_add]
              congr 1; ring
            calc
              (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) +
                  ι (a : ZMod p) * ι (n : ZMod p) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1)
                = ((-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) +
                    ι (a : ZMod p) * ι (n : ZMod p)) *
                    (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) := by ring
              _ = ι (a : ZMod p) * (-ι (a : ZMod p) * ι ((n : ZMod p) - 1)) ^ (n - 1) := by
                rw [hcoeff]
          rw [hcomb]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_sub,
            Int.cast_one, Int.cast_natCast, map_intCast, map_sub, map_one, map_natCast]
          ring
        rw [← intCast_algClosure_eq_zero_iff, ← hident, mul_eq_zero]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hun_pow_nz⟩
      constructor
      · rintro ⟨hf0, hdf0⟩
        change ζ ^ n + ι (a : ZMod p) * ζ ^ (n - 1) + ι (c : ZMod p) = 0 at hf0
        change ι (n : ZMod p) * ζ ^ (n - 1) +
            ι (a : ZMod p) * ι ((n : ZMod p) - 1) * ζ ^ (n - 2) = 0 at hdf0
        have hζ_nz : ζ ≠ 0 := by
          rintro rfl
          rw [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0),
            mul_zero, add_zero, zero_add] at hf0
          exact hc_nz hf0
        have hlin : ι (n : ZMod p) * ζ +
            ι (a : ZMod p) * ι ((n : ZMod p) - 1) = 0 := by
          have hmul : ζ ^ (n - 2) *
              (ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1)) = 0 := by
            calc
              ζ ^ (n - 2) * (ι (n : ZMod p) * ζ + ι (a : ZMod p) * ι ((n : ZMod p) - 1))
                = ι (n : ZMod p) * (ζ * ζ ^ (n - 2)) +
                    ι (a : ZMod p) * ι ((n : ZMod p) - 1) * ζ ^ (n - 2) := by ring
              _ = 0 := by rwa [← hζn1]
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero (n - 2) hζ_nz)
        have hζ_eq : ζ = ι n₂ := by
          dsimp [n₂]
          rw [map_neg, map_mul, map_mul, map_inv₀]
          apply mul_left_cancel₀ hn_nz
          calc
            ι (n : ZMod p) * ζ = -(ι (a : ZMod p) * ι ((n : ZMod p) - 1)) :=
              eq_neg_of_add_eq_zero_left hlin
            _ = ι (n : ZMod p) *
                -((ι (n : ZMod p))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 1)) := by
              rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
        exact ⟨hζ_eq, halg_val.mp (hζ_eq ▸ hf0)⟩
      · rintro ⟨rfl, hdvd⟩
        refine ⟨halg_val.mpr hdvd, ?_⟩
        change ι (n : ZMod p) * (ι n₂) ^ (n - 1) +
            ι (a : ZMod p) * ι ((n : ZMod p) - 1) * (ι n₂) ^ (n - 2) = 0
        rw [hζn1]
        dsimp [n₂]
        rw [map_neg, map_mul, map_mul, map_inv₀]
        calc
          ι (n : ZMod p) * (-((ι (n : ZMod p))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
              (-((ι (n : ZMod p))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 1))) ^ (n - 2)) +
              ι (a : ZMod p) * ι ((n : ZMod p) - 1) *
              (-((ι (n : ZMod p))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 1))) ^ (n - 2)
            = (-(ι (n : ZMod p) * (ι (n : ZMod p))⁻¹) + 1) *
                (ι (a : ZMod p) * ι ((n : ZMod p) - 1)) *
                (-((ι (n : ZMod p))⁻¹ * ι (a : ZMod p) * ι ((n : ZMod p) - 1))) ^ (n - 2) := by
              ring
          _ = 0 := by rw [mul_inv_cancel₀ hn_nz, neg_add_cancel, zero_mul, zero_mul]
    rw [not_dvd_X_sub_C_iff_aeval_ne_zero]
    simp only [hpn, false_or]
    constructor
    · intro hall
      by_cases hexpr : (p : ℤ) ∣ (c * (n : ℤ) ^ n + a * (-a * ((n : ℤ) - 1)) ^ (n - 1))
      · obtain ⟨hf0, hdf0⟩ := (hrep_iff (ι n₂)).mpr ⟨rfl, hexpr⟩
        exact Or.inr (hall (ι n₂) hf0 hdf0)
      · exact Or.inl hexpr
    · rintro (hexpr | hM) ζ hf0 hdf0
      · obtain ⟨_, hdvd⟩ := (hrep_iff ζ).mp ⟨hf0, hdf0⟩
        exact False.elim (hexpr hdvd)
      · obtain ⟨rfl, _⟩ := (hrep_iff ζ).mp ⟨hf0, hdf0⟩
        exact hM

end Papers.arxiv_2408_14524
