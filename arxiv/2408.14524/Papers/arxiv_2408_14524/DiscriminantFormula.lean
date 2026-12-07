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

public import Papers.arxiv_2408_14524.QuadrinomialBase
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Closed-Form Discriminant Formula for Monic Quadrinomials

This module proves Gajdzica's explicit formula for the discriminant of a monic integer
quadrinomial $f(X) = X^n + a X^{n-1} + b X + c$ with $n > 4$ and $abc \neq 0$, via resultant
factorization over the algebraic closure of the rational function field $\mathbb{Q}(X_0, X_1, X_2)$,
and provides a concrete numerical counterexample refuting the unedited sign/bracket placement in
the source preprint.

## Main declarations

* `Papers.arxiv_2408_14524.discr_quadrinomial`: closed-form discriminant formula for
  $X^n + a X^{n-1} + b X + c$ when $n > 4$ and $abc \neq 0$.
* `Papers.arxiv_2408_14524.discr_quadrinomial_unedited_counterexample`: refutation of the
  unedited sign transcription at $(n, a, b, c) = (5, 1, 3, 6)$.

## Source correspondence

* Display `\label{E1}` (first equation, lines 149–153): `discr_quadrinomial`,
  `discr_quadrinomial_unedited_counterexample`.

## Formalization Notes

In `arXiv:2408.14524v2`, the displayed discriminant formula `\label{E1}` (lines 149–153; repeated
in lines 287–294 and 472–478) writes `+ \sum_{i=0}^{\lfloor (n-3)/2 \rfloor} [...]` inside the
outer `(-1)^{(n+2)(n-1)/2}[...]` bracket and places `-(1 + (-1)^n) ...` outside that bracket.
Both terms appear with `-` inside the outer sign bracket (`discr_quadrinomial`), and evaluating
at $(n, a, b, c) = (5, 1, 3, 6)$ gives `-2288277` instead of the true discriminant `2523285`
(`discr_quadrinomial_unedited_counterexample`).
-/

public section

open Polynomial

namespace Papers.arxiv_2408_14524

private theorem monic_resultant_mul_right {R : Type*} [CommRing R] {f g₁ g₂ : R[X]} (hf : f.Monic)
    {m d₁ d₂ : ℕ} (hm : f.natDegree = m) (hg₁ : g₁.natDegree ≤ d₁) (hg₂ : g₂.natDegree ≤ d₂) :
    f.resultant (g₁ * g₂) m (d₁ + d₂) =
      f.resultant g₁ m d₁ * f.resultant g₂ m d₂ := by
  subst hm
  rw [hf.resultant_of_le (natDegree_mul_le.trans (Nat.add_le_add hg₁ hg₂)),
    ← hf.resultant_of_le natDegree_mul_le,
    resultant_mul_right f g₁ g₂ f.natDegree le_rfl,
    ← hf.resultant_of_le hg₁, ← hf.resultant_of_le hg₂]

private theorem exists_sq_eq {L : Type*} [Field L] [IsAlgClosed L] (d : L) :
    ∃ s : L, s ^ 2 = d := by
  have hdeg : (X ^ 2 - C d).degree ≠ 0 := by
    rw [degree_eq_natDegree (monic_X_pow_sub_C d (by omega : 2 ≠ 0)).ne_zero,
      natDegree_X_pow_sub_C]
    decide
  obtain ⟨s, hs0⟩ := IsAlgClosed.exists_aeval_eq_zero L (X ^ 2 - C d) hdeg
  exact ⟨s, sub_eq_zero.mp (by simpa using hs0)⟩

private def evenBinomSum {R : Type*} [CommRing R] (m : ℕ) (u d : R) : R :=
  ∑ i ∈ Finset.range (m / 2 + 1), (m.choose (2 * i) : R) * u ^ (m - 2 * i) * d ^ i

private theorem sum_range_even_filter {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), if k % 2 = 0 then g (k / 2) else 0) =
        ∑ i ∈ Finset.range (m / 2 + 1), g i
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_even_filter g m]
    by_cases hpar : (m + 1) % 2 = 0
    · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      rw [ite_eq_left hpar, hdiv, Finset.sum_range_succ _ (m / 2 + 1)]
    · have hdiv : (m + 1) / 2 = m / 2 := by omega
      rw [ite_eq_right hpar, add_zero, hdiv]

private theorem add_pow_add_sub_pow_eq_two_mul_evenBinomSum {R : Type*} [CommRing R]
    (m : ℕ) (u s : R) :
    (u + s) ^ m + (u - s) ^ m = 2 * evenBinomSum m u (s ^ 2) := by
  have h1 : u + s = s + u := add_comm u s
  have h2 : u - s = -s + u := by ring
  rw [h1, h2, add_pow s u m, add_pow (-s) u m, ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      s ^ k * u ^ (m - k) * (m.choose k : R) + (-s) ^ k * u ^ (m - k) * (m.choose k : R) =
        if k % 2 = 0 then
          2 * ((m.choose (2 * (k / 2)) : R) * u ^ (m - 2 * (k / 2)) * (s ^ 2) ^ (k / 2))
        else 0 := by
    intro k _
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hpar : 2 * j % 2 = 0 := by omega
      have hdiv : 2 * j / 2 = j := by omega
      rw [ite_eq_left hpar, hdiv, pow_mul, pow_mul, neg_sq]
      ring
    · have hpar : ¬ (2 * j + 1) % 2 = 0 := by omega
      rw [ite_eq_right hpar, pow_add, pow_one, pow_add, pow_one, pow_mul, pow_mul, neg_sq]
      ring
  rw [Finset.sum_congr rfl hterm,
    sum_range_even_filter (fun i ↦ 2 * ((m.choose (2 * i) : R) * u ^ (m - 2 * i) * (s ^ 2) ^ i)) m,
    evenBinomSum, Finset.mul_sum]

private theorem evenBinomSum_succ_succ {L : Type*} [Field L] [IsAlgClosed L]
    (h2 : (2 : L) ≠ 0) (m : ℕ) (u d : L) :
    evenBinomSum (m + 2) u d =
      2 * u * evenBinomSum (m + 1) u d - (u ^ 2 - d) * evenBinomSum m u d := by
  obtain ⟨s, hs⟩ := exists_sq_eq d
  have hrec : ((u + s) ^ (m + 2) + (u - s) ^ (m + 2)) =
      2 * u * ((u + s) ^ (m + 1) + (u - s) ^ (m + 1)) -
        (u ^ 2 - s ^ 2) * ((u + s) ^ m + (u - s) ^ m) := by
    ring
  rw [add_pow_add_sub_pow_eq_two_mul_evenBinomSum (m + 2) u s,
    add_pow_add_sub_pow_eq_two_mul_evenBinomSum (m + 1) u s,
    add_pow_add_sub_pow_eq_two_mul_evenBinomSum m u s, hs] at hrec
  apply mul_left_cancel₀ h2
  linear_combination hrec

private theorem resultant_quadrinomial_mul_deriv_eq {L : Type*} [Field L] {n : ℕ} (hn : 4 < n)
    {A B C₀ s : L} (hB0 : B ≠ 0) (hn1_ne : ((n : L) - 1) ≠ 0) (h2_ne : (2 : L) ≠ 0)
    (hs : s ^ 2 = ((2 - (n : L)) * A * B - C₀ * (n : L)) ^ 2 -
      4 * A * B * C₀ * ((n : L) - 1) ^ 2) :
    let fL : L[X] := X ^ n + C A * X ^ (n - 1) + C B * X + C C₀
    let U : L := (2 - (n : L)) * A * B - C₀ * (n : L)
    let r₁ : L := (U + s) / (2 * ((n : L) - 1) * B)
    let r₂ : L := (U - s) / (2 * ((n : L) - 1) * B)
    C₀ * (C₀ - A * B) * (-1 : L) ^ (n * (n - 1) / 2) * fL.discr =
      (-(((n : L) - 1) * B)) ^ n * eval r₁ fL * eval r₂ fL := by
  intro fL U r₁ r₂
  have hn2 : 2 ≤ n := by omega
  have hfL_monic : fL.Monic := monic_X_pow_add_C_mul_quadrinomial hn2 A B C₀
  have hfL_deg : fL.natDegree = n := natDegree_X_pow_add_C_mul_quadrinomial hn2 A B C₀
  let Q : L[X] := C (((n : L) - 1) * B) * X ^ 2 - C U * X + C (((n : L) - 1) * A * C₀)
  have hbezL :
      X * (X + C A) * derivative fL = -Q + fL * (C (n : L) * X + C (A * ((n : L) - 1))) := by
    have hb := bezout_X_pow_add_C_mul_quadrinomial hn2 A B C₀
    dsimp [fL, Q, U] at hb ⊢
    simp only [C_sub, C_add, C_mul, C_ofNat] at hb ⊢
    linear_combination -hb
  have hWay1 :
      fL.resultant (X * (X + C A) * derivative fL) n (n + 1) =
        C₀ * (C₀ - A * B) * (-1 : L) ^ (n * (n - 1) / 2) * fL.discr := by
    have hdeg_X : (X : L[X]).natDegree ≤ 1 := natDegree_X_le
    have hdeg_XA : (X + C A : L[X]).natDegree ≤ 1 := by compute_degree!
    have hdeg_df : (derivative fL).natDegree ≤ n - 1 := hfL_deg ▸ natDegree_derivative_le fL
    have hexp : 2 + (n - 1) = n + 1 := by omega
    have hmul1 :
        fL.resultant ((X * (X + C A)) * derivative fL) n (n + 1) =
          fL.resultant (X * (X + C A)) n 2 * fL.resultant (derivative fL) n (n - 1) := by
      rw [← hexp]
      exact monic_resultant_mul_right hfL_monic hfL_deg
        (natDegree_mul_le.trans (Nat.add_le_add hdeg_X hdeg_XA)) hdeg_df
    have hmul2 :
        fL.resultant (X * (X + C A)) n 2 =
          fL.resultant X n 1 * fL.resultant (X + C A) n 1 :=
      monic_resultant_mul_right hfL_monic hfL_deg hdeg_X hdeg_XA
    have hres_X : fL.resultant X n 1 = (-1 : L) ^ n * C₀ := by
      have hX0 : (X : L[X]) = X - C 0 := by simp
      rw [hX0, resultant_X_sub_C_right fL n 0 hfL_deg.le]
      have hn0 : n ≠ 0 := by omega
      have hn1_0 : n - 1 ≠ 0 := by omega
      simp [fL, hn0, hn1_0]
    have hres_XA : fL.resultant (X + C A) n 1 = (-1 : L) ^ n * (C₀ - A * B) := by
      rw [resultant_X_add_C_right fL n A hfL_deg.le]
      dsimp [fL]
      simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
      have hpowA : (-A) ^ n + A * (-A) ^ (n - 1) = 0 := by
        have hexpA : n = (n - 1) + 1 := by omega
        nth_rw 1 [hexpA]
        rw [pow_add, pow_one]
        ring
      linear_combination (-1 : L) ^ n * hpowA
    have hres_df :
        fL.resultant (derivative fL) n (n - 1) = (-1 : L) ^ (n * (n - 1) / 2) * fL.discr := by
      simpa [hfL_deg] using hfL_monic.resultant_deriv
    rw [hmul1, hmul2, hres_X, hres_XA, hres_df]
    have hsign2 : ((-1 : L) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination C₀ * (C₀ - A * B) * (-1 : L) ^ (n * (n - 1) / 2) * fL.discr * hsign2
  have hr_sum : r₁ + r₂ = U / (((n : L) - 1) * B) := by
    dsimp [r₁, r₂]
    field_simp
    ring
  have hr_prod : r₁ * r₂ = A * C₀ / B := by
    have hdiff : (U + s) * (U - s) = 4 * A * B * C₀ * ((n : L) - 1) ^ 2 := by
      calc
        (U + s) * (U - s) = U ^ 2 - s ^ 2 := by ring
        _ = 4 * A * B * C₀ * ((n : L) - 1) ^ 2 := by rw [hs]; dsimp [U]; ring
    dsimp [r₁, r₂]
    rw [div_mul_div_comm, hdiff]
    field_simp
    ring
  have hnegQ_fact : -Q = C (-(((n : L) - 1) * B)) * ((X - C r₁) * (X - C r₂)) := by
    have hcoeff1 : (-(((n : L) - 1) * B)) * (-(r₁ + r₂)) = U := by
      rw [hr_sum]; field_simp
    have hcoeff0 : (-(((n : L) - 1) * B)) * (r₁ * r₂) = -(((n : L) - 1) * A * C₀) := by
      rw [hr_prod]; field_simp
    dsimp [Q]
    calc
      -(C (((n : L) - 1) * B) * X ^ 2 - C U * X + C (((n : L) - 1) * A * C₀)) =
          C (-(((n : L) - 1) * B)) * X ^ 2 +
            C ((-(((n : L) - 1) * B)) * (-(r₁ + r₂))) * X +
            C ((-(((n : L) - 1) * B)) * (r₁ * r₂)) := by
        rw [hcoeff1, hcoeff0]; simp only [C_neg]; ring
      _ = C (-(((n : L) - 1) * B)) * ((X - C r₁) * (X - C r₂)) := by
        simp only [C_mul, C_neg, C_add]; ring
  rw [← hWay1, hbezL]
  have hdeg_lin : (C (n : L) * X + C (A * ((n : L) - 1))).natDegree + n ≤ n + 1 := by
    have h1 : (C (n : L) * X + C (A * ((n : L) - 1))).natDegree ≤ 1 := by compute_degree!
    omega
  have hdeg_negQ : (-Q).natDegree ≤ 2 := by dsimp [Q]; compute_degree!
  rw [resultant_add_mul_right fL (-Q) _ n (n + 1) hdeg_lin hfL_deg.le]
  have hle2 : (-Q).natDegree ≤ n + 1 := hdeg_negQ.trans (by omega)
  have hres_le : fL.resultant (-Q) n (n + 1) = fL.resultant (-Q) n 2 := by
    have h12 := (hfL_monic.resultant_of_le hle2).trans (hfL_monic.resultant_of_le hdeg_negQ).symm
    rwa [hfL_deg] at h12
  rw [hres_le, hnegQ_fact, resultant_C_mul_right,
    monic_resultant_mul_right hfL_monic hfL_deg (natDegree_X_sub_C_le r₁) (natDegree_X_sub_C_le r₂),
    resultant_X_sub_C_right fL n r₁ hfL_deg.le, resultant_X_sub_C_right fL n r₂ hfL_deg.le]
  have hsign2 : ((-1 : L) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(((n : L) - 1) * B)) ^ n * eval r₁ fL * eval r₂ fL * hsign2

private theorem discr_quadrinomial_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {n : ℕ} (hn : 4 < n) {A B C₀ : L} (hB0 : B ≠ 0) (hC0 : C₀ ≠ 0)
    (hCAB : C₀ - A * B ≠ 0) (hn1_ne : ((n : L) - 1) ≠ 0) (h2_ne : (2 : L) ≠ 0) :
    let fL : L[X] := X ^ n + C A * X ^ (n - 1) + C B * X + C C₀
    let U : L := (2 - (n : L)) * A * B - C₀ * (n : L)
    let Δ : L := U ^ 2 - 4 * A * B * C₀ * ((n : L) - 1) ^ 2
    fL.discr =
      (-1 : L) ^ ((n + 2) * (n - 1) / 2) *
        (((n : L) - 1) ^ (n - 1) * (A ^ n * C₀ ^ (n - 2) + B ^ n) -
          (2 * (n : L) * ((n : L) - 1) ^ 2 * A * B * C₀ * evenBinomSum (n - 3) U Δ +
              ((n : L) ^ 2 * C₀ - A * B) * evenBinomSum (n - 2) U Δ) /
            (2 : L) ^ (n - 3)) := by
  intro fL U Δ
  obtain ⟨s, hs⟩ := exists_sq_eq Δ
  let r₁ : L := (U + s) / (2 * ((n : L) - 1) * B)
  let r₂ : L := (U - s) / (2 * ((n : L) - 1) * B)
  have hres := resultant_quadrinomial_mul_deriv_eq hn hB0 hn1_ne h2_ne hs
  have hr_sum : r₁ + r₂ = U / (((n : L) - 1) * B) := by dsimp [r₁, r₂]; field_simp; ring
  have hr_prod : r₁ * r₂ = A * C₀ / B := by
    have hdiff : (U + s) * (U - s) = 4 * A * B * C₀ * ((n : L) - 1) ^ 2 := by
      calc
        (U + s) * (U - s) = U ^ 2 - s ^ 2 := by ring
        _ = 4 * A * B * C₀ * ((n : L) - 1) ^ 2 := by rw [hs]; dsimp [Δ]; ring
    dsimp [r₁, r₂]; rw [div_mul_div_comm, hdiff]; field_simp; ring
  have hroot_quad : ∀ r : L, (r = r₁ ∨ r = r₂) →
      ((n : L) - 1) * B * r ^ 2 - U * r + ((n : L) - 1) * A * C₀ = 0 := by
    intro r hr
    have hfac : ((n : L) - 1) * B * (r - r₁) * (r - r₂) =
        ((n : L) - 1) * B * r ^ 2 - U * r + ((n : L) - 1) * A * C₀ := by
      have hcalc : (r - r₁) * (r - r₂) = r ^ 2 - (r₁ + r₂) * r + r₁ * r₂ := by ring
      rw [mul_assoc, hcalc, hr_sum, hr_prod]; field_simp
    rw [← hfac]
    rcases hr with rfl | rfl <;> ring
  have hcross_term : ∀ r r' : L, (r = r₁ ∨ r = r₂) → r * r' = A * C₀ / B →
      ((n : L) - 1) * B * (r ^ (n - 1) * (r + A) * (B * r' + C₀)) =
        -C₀ * (C₀ - A * B) * ((n : L) * r ^ (n - 1) + ((n : L) - 1) * A * r ^ (n - 2)) := by
    intro r r' hr hrr'
    have hBr : r * (B * r' + C₀) = C₀ * (r + A) := by
      have h1 : B * (r * r') = A * C₀ := by rw [hrr']; field_simp
      linear_combination h1
    have hsqA : ((n : L) - 1) * B * (r + A) ^ 2 =
        -(C₀ - A * B) * ((n : L) * r + ((n : L) - 1) * A) := by
      have hq := hroot_quad r hr; dsimp [U] at hq; linear_combination hq
    have hexp : n - 1 = (n - 2) + 1 := by omega
    calc
      ((n : L) - 1) * B * (r ^ (n - 1) * (r + A) * (B * r' + C₀)) =
          r ^ (n - 2) * (((n : L) - 1) * B * ((r + A) * (r * (B * r' + C₀)))) := by
        rw [hexp, pow_add, pow_one]; ring
      _ = r ^ (n - 2) * (C₀ * (((n : L) - 1) * B * (r + A) ^ 2)) := by
        rw [hBr]; ring
      _ = r ^ (n - 2) * (C₀ * (-(C₀ - A * B) * ((n : L) * r + ((n : L) - 1) * A))) := by
        rw [hsqA]
      _ = -C₀ * (C₀ - A * B) * ((n : L) * r ^ (n - 1) + ((n : L) - 1) * A * r ^ (n - 2)) := by
        rw [hexp, pow_add, pow_one]; ring
  have heval_prod :
      ((n : L) - 1) * B ^ n * (eval r₁ fL * eval r₂ fL) =
        -C₀ * (C₀ - A * B) *
          (A ^ n * C₀ ^ (n - 2) + B ^ n +
            B ^ (n - 1) *
              ((n : L) * (r₁ ^ (n - 1) + r₂ ^ (n - 1)) +
                ((n : L) - 1) * A * (r₁ ^ (n - 2) + r₂ ^ (n - 2)))) := by
    have hev : ∀ r : L, eval r fL = r ^ (n - 1) * (r + A) + (B * r + C₀) := fun r ↦ by
      dsimp [fL]; simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
      have hexp : n = (n - 1) + 1 := by omega
      nth_rw 1 [hexp]; rw [pow_add, pow_one]; ring
    have hBpow : B ^ n = B ^ (n - 1) * B := by
      have hexp : n = (n - 1) + 1 := by omega
      nth_rw 1 [hexp]; rw [pow_add, pow_one]
    have hp1 : B ^ n * ((r₁ * r₂) ^ (n - 1) * ((n : L) - 1) * (r₁ + A) * (r₂ + A)) =
        -C₀ * (C₀ - A * B) * (A ^ n * C₀ ^ (n - 2)) := by
      have hlinA : ((n : L) - 1) * B * ((r₁ + A) * (r₂ + A)) = -A * (C₀ - A * B) := by
        have hcalc : (r₁ + A) * (r₂ + A) = r₁ * r₂ + A * (r₁ + r₂) + A ^ 2 := by ring
        rw [hcalc, hr_prod, hr_sum]; dsimp [U]; field_simp; ring
      have hBrp : B ^ (n - 1) * (r₁ * r₂) ^ (n - 1) = A ^ (n - 1) * C₀ ^ (n - 1) := by
        rw [← mul_pow, hr_prod, mul_div_cancel₀ _ hB0, mul_pow]
      have hApow : A ^ n = A ^ (n - 1) * A := by
        have hexpA : n = (n - 1) + 1 := by omega
        nth_rw 1 [hexpA]; rw [pow_add, pow_one]
      have hCpow : C₀ ^ (n - 1) = C₀ ^ (n - 2) * C₀ := by
        have hexpC : n - 1 = (n - 2) + 1 := by omega
        nth_rw 1 [hexpC]; rw [pow_add, pow_one]
      calc
        B ^ n * ((r₁ * r₂) ^ (n - 1) * ((n : L) - 1) * (r₁ + A) * (r₂ + A)) =
            (B ^ (n - 1) * (r₁ * r₂) ^ (n - 1)) *
              (((n : L) - 1) * B * ((r₁ + A) * (r₂ + A))) := by rw [hBpow]; ring
        _ = (A ^ (n - 1) * C₀ ^ (n - 1)) * (-A * (C₀ - A * B)) := by rw [hBrp, hlinA]
        _ = -C₀ * (C₀ - A * B) * (A ^ n * C₀ ^ (n - 2)) := by
          rw [hApow, hCpow]; ring
    have hp4 : ((n : L) - 1) * ((B * r₁ + C₀) * (B * r₂ + C₀)) = -C₀ * (C₀ - A * B) := by
      have hcalc : (B * r₁ + C₀) * (B * r₂ + C₀) =
          B ^ 2 * (r₁ * r₂) + B * C₀ * (r₁ + r₂) + C₀ ^ 2 := by ring
      rw [hcalc, hr_prod, hr_sum]; dsimp [U]; field_simp; ring
    have hc1 := hcross_term r₁ r₂ (Or.inl rfl) hr_prod
    have hc2 := hcross_term r₂ r₁ (Or.inr rfl) (mul_comm r₂ r₁ ▸ hr_prod)
    rw [hev r₁, hev r₂]
    have hexpand :
        ((n : L) - 1) * B ^ n *
            ((r₁ ^ (n - 1) * (r₁ + A) + (B * r₁ + C₀)) *
              (r₂ ^ (n - 1) * (r₂ + A) + (B * r₂ + C₀))) =
          B ^ n * ((r₁ * r₂) ^ (n - 1) * ((n : L) - 1) * (r₁ + A) * (r₂ + A)) +
            B ^ (n - 1) * (((n : L) - 1) * B * (r₁ ^ (n - 1) * (r₁ + A) * (B * r₂ + C₀))) +
            B ^ (n - 1) * (((n : L) - 1) * B * (r₂ ^ (n - 1) * (r₂ + A) * (B * r₁ + C₀))) +
            B ^ n * (((n : L) - 1) * ((B * r₁ + C₀) * (B * r₂ + C₀))) := by
      rw [mul_pow r₁ r₂ (n - 1), hBpow]; ring
    rw [hexpand, hp1, hc1, hc2, hp4]; ring
  have hr_pow_sum :
      ((n : L) - 1) ^ (n - 1) * B ^ (n - 1) *
          ((n : L) * (r₁ ^ (n - 1) + r₂ ^ (n - 1)) +
            ((n : L) - 1) * A * (r₁ ^ (n - 2) + r₂ ^ (n - 2))) =
        -((2 * (n : L) * ((n : L) - 1) ^ 2 * A * B * C₀ * evenBinomSum (n - 3) U Δ +
            ((n : L) ^ 2 * C₀ - A * B) * evenBinomSum (n - 2) U Δ) /
          (2 : L) ^ (n - 3)) := by
    have hr1_pow : ∀ k : ℕ, r₁ ^ k + r₂ ^ k =
        2 * evenBinomSum k U Δ / (2 ^ k * ((n : L) - 1) ^ k * B ^ k) := fun k ↦ by
      dsimp [r₁, r₂]
      rw [div_pow, div_pow, ← add_div, add_pow_add_sub_pow_eq_two_mul_evenBinomSum k U s, hs,
        mul_pow, mul_pow]
    have hexp1 : n - 1 = (n - 3) + 2 := by omega
    have hexp2 : n - 2 = (n - 3) + 1 := by omega
    have hrec_n : evenBinomSum (n - 1) U Δ =
        2 * U * evenBinomSum (n - 2) U Δ -
          4 * A * B * C₀ * ((n : L) - 1) ^ 2 * evenBinomSum (n - 3) U Δ := by
      rw [hexp1, hexp2, evenBinomSum_succ_succ h2_ne (n - 3) U Δ]
      have hUΔ : U ^ 2 - Δ = 4 * A * B * C₀ * ((n : L) - 1) ^ 2 := by dsimp [Δ]; ring
      rw [hUΔ]
    rw [hr1_pow (n - 1), hr1_pow (n - 2), hrec_n]
    have hB_split : ((n : L) - 1) ^ (n - 1) = ((n : L) - 1) ^ (n - 2) * ((n : L) - 1) := by
      rw [hexp1, hexp2, pow_add, pow_add]; ring
    have hB_split2 : B ^ (n - 1) = B ^ (n - 2) * B := by
      rw [hexp1, hexp2, pow_add, pow_add]; ring
    have h2_9 : (2 : L) ^ (n - 1) = (2 : L) ^ (n - 3) * 2 * 2 := by
      rw [hexp1, pow_add]; ring
    have h2_8 : (2 : L) ^ (n - 2) = (2 : L) ^ (n - 3) * 2 := by rw [hexp2, pow_add, pow_one]
    have hn1_nz : ((n : L) - 1) ^ (n - 2) ≠ 0 := pow_ne_zero _ hn1_ne
    have hB_nz : B ^ (n - 2) ≠ 0 := pow_ne_zero _ hB0
    have h2_nz : (2 : L) ^ (n - 3) ≠ 0 := pow_ne_zero _ h2_ne
    dsimp [U]; rw [h2_9, h2_8, hB_split, hB_split2]; field_simp; ring
  have hcomb :
      C₀ * (C₀ - A * B) * ((-1 : L) ^ (n * (n - 1) / 2) * fL.discr) =
        C₀ * (C₀ - A * B) * ((-1 : L) ^ (n + 1) *
          (((n : L) - 1) ^ (n - 1) * (A ^ n * C₀ ^ (n - 2) + B ^ n) -
            (2 * (n : L) * ((n : L) - 1) ^ 2 * A * B * C₀ * evenBinomSum (n - 3) U Δ +
                ((n : L) ^ 2 * C₀ - A * B) * evenBinomSum (n - 2) U Δ) /
              (2 : L) ^ (n - 3))) := by
    have hpow_neg : (-(((n : L) - 1) * B)) ^ n =
        (-1 : L) ^ n * ((n : L) - 1) ^ (n - 1) * (((n : L) - 1) * B ^ n) := by
      have hexp : n = (n - 1) + 1 := by omega
      calc
        (-(((n : L) - 1) * B)) ^ n = (-1 * (((n : L) - 1) * B)) ^ n := by ring_nf
        _ = (-1 : L) ^ n * (((n : L) - 1) ^ n * B ^ n) := by rw [mul_pow, mul_pow]
        _ = (-1 : L) ^ n * ((n : L) - 1) ^ (n - 1) * (((n : L) - 1) * B ^ n) := by
          nth_rw 3 [hexp]; rw [pow_add, pow_one]; ring
    have hneg1_succ : (-1 : L) ^ (n + 1) = -((-1 : L) ^ n) := by rw [pow_succ]; ring
    have hres' : C₀ * (C₀ - A * B) * (-1 : L) ^ (n * (n - 1) / 2) * fL.discr =
        (-1 : L) ^ n * ((n : L) - 1) ^ (n - 1) * (((n : L) - 1) * B ^ n *
          (eval r₁ fL * eval r₂ fL)) := by
      dsimp [fL, r₁, r₂, U] at hres; rw [hres, hpow_neg]; ring
    rw [heval_prod] at hres'; rw [hneg1_succ]
    linear_combination hres' - (-1 : L) ^ n * C₀ * (C₀ - A * B) * hr_pow_sum
  have hcomb' := mul_left_cancel₀ (mul_ne_zero hC0 hCAB) hcomb
  have hsign_rel :
      (-1 : L) ^ ((n + 2) * (n - 1) / 2) =
        (-1 : L) ^ (n * (n - 1) / 2) * (-1 : L) ^ (n + 1) := by
    have hdiv : (n + 2) * (n - 1) / 2 = n * (n - 1) / 2 + (n - 1) := by
      have hmul : (n + 2) * (n - 1) = n * (n - 1) + 2 * (n - 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have hpar : (-1 : L) ^ (n - 1) = (-1 : L) ^ (n + 1) := by
      have hexp : n + 1 = (n - 1) + 2 := by omega
      rw [hexp, pow_add]; norm_num
    rw [hdiv, pow_add, hpar]
  have hsq_sign : ((-1 : L) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsign_rel]
  linear_combination (-1 : L) ^ (n * (n - 1) / 2) * hcomb' - fL.discr * hsq_sign

private def evalVec3 {R : Type*} (x₀ x₁ x₂ : R) : Fin 3 → R
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

private theorem universal_quadrinomial_discr_eq_poly {n : ℕ} (hn : 4 < n)
    (a b c : ℚ) :
    let fQ : ℚ[X] := X ^ n + C a * X ^ (n - 1) + C b * X + C c
    let u : ℚ := (2 - (n : ℚ)) * a * b - c * n
    let d : ℚ := ((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2
    fQ.discr =
      (-1 : ℚ) ^ ((n + 2) * (n - 1) / 2) *
        ((n - 1 : ℚ) ^ (n - 1) * (a ^ n * c ^ (n - 2) + b ^ n) -
          (2 * n * (n - 1 : ℚ) ^ 2 * a * b * c * evenBinomSum (n - 3) u d +
              ((n : ℚ) ^ 2 * c - a * b) * evenBinomSum (n - 2) u d) /
            2 ^ (n - 3)) := by
  dsimp only
  let R₃ := MvPolynomial (Fin 3) ℚ
  let K₃ := FractionRing R₃
  let L := AlgebraicClosure K₃
  let ιRL : R₃ →+* L := (algebraMap K₃ L).comp (algebraMap R₃ K₃)
  have hι_inj : Function.Injective ιRL :=
    (RingHom.injective (algebraMap K₃ L)).comp (IsFractionRing.injective R₃ K₃)
  let X₀ : R₃ := MvPolynomial.X 0
  let X₁ : R₃ := MvPolynomial.X 1
  let X₂ : R₃ := MvPolynomial.X 2
  let fR : R₃[X] := X ^ n + C X₀ * X ^ (n - 1) + C X₁ * X + C X₂
  have hfR_monic : fR.Monic := monic_X_pow_add_C_mul_quadrinomial (by omega : 2 ≤ n) X₀ X₁ X₂
  let uR : R₃ := (2 - (n : R₃)) * X₀ * X₁ - X₂ * (n : R₃)
  let dR : R₃ := ((n - 2 : R₃) * X₀ * X₁ + X₂ * (n : R₃)) ^ 2 -
    4 * X₀ * X₁ * X₂ * (n - 1 : R₃) ^ 2
  let inv2 : R₃ := MvPolynomial.C ((2 : ℚ) ^ (n - 3))⁻¹
  let rhsR : R₃ :=
    (-1 : R₃) ^ ((n + 2) * (n - 1) / 2) *
      ((n - 1 : R₃) ^ (n - 1) * (X₀ ^ n * X₂ ^ (n - 2) + X₁ ^ n) -
        inv2 *
          (2 * (n : R₃) * (n - 1 : R₃) ^ 2 * X₀ * X₁ * X₂ * evenBinomSum (n - 3) uR dR +
            ((n : R₃) ^ 2 * X₂ - X₀ * X₁) * evenBinomSum (n - 2) uR dR))
  suffices huniv : fR.discr = rhsR by
    let φ : R₃ →+* ℚ := MvPolynomial.eval (evalVec3 a b c)
    have hX0 : φ X₀ = a := MvPolynomial.eval_X 0
    have hX1 : φ X₁ = b := MvPolynomial.eval_X 1
    have hX2 : φ X₂ = c := MvPolynomial.eval_X 2
    have hφ_inv2 : φ inv2 = ((2 : ℚ) ^ (n - 3))⁻¹ := MvPolynomial.eval_C _
    have hmap_f : fR.map φ = X ^ n + C a * X ^ (n - 1) + C b * X + C c := by
      dsimp [fR]; simp [hX0, hX1, hX2]
    have hφ_u : φ uR = (2 - (n : ℚ)) * a * b - c * n := by
      dsimp [uR]
      simp only [map_sub, map_mul, map_ofNat, map_natCast, hX0, hX1, hX2]
    have hφ_d : φ dR = ((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2 := by
      dsimp [dR]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_natCast, map_one,
        hX0, hX1, hX2]
    have hφ_even : ∀ k : ℕ,
        φ (evenBinomSum k uR dR) =
          evenBinomSum k ((2 - (n : ℚ)) * a * b - c * n)
            (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) := fun k ↦ by
      simp [evenBinomSum, hφ_u, hφ_d]
    rw [← hmap_f, hfR_monic.discr_map φ, huniv]
    dsimp [rhsR]
    simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_ofNat, map_natCast,
      hφ_inv2, hφ_even, hX0, hX1, hX2, div_eq_inv_mul]
  apply hι_inj
  let A : L := ιRL X₀
  let B : L := ιRL X₁
  let C₀ : L := ιRL X₂
  let ψ : R₃ →+* ℚ := MvPolynomial.eval (evalVec3 1 1 2)
  have hB0 : B ≠ 0 := fun h ↦ by
    have hev := congrArg ψ (hι_inj (show ιRL X₁ = ιRL 0 by rw [map_zero]; exact h))
    have h1 : ψ X₁ = 1 := MvPolynomial.eval_X 1
    rw [h1, map_zero] at hev; exact one_ne_zero hev
  have hC0 : C₀ ≠ 0 := fun h ↦ by
    have hev := congrArg ψ (hι_inj (show ιRL X₂ = ιRL 0 by rw [map_zero]; exact h))
    have h2 : ψ X₂ = 2 := MvPolynomial.eval_X 2
    rw [h2, map_zero] at hev; exact two_ne_zero hev
  have hCAB : C₀ - A * B ≠ 0 := fun h ↦ by
    have hmap0 : ιRL (X₂ - X₀ * X₁) = ιRL 0 := by
      rw [map_sub, map_mul, map_zero]; exact h
    have hev := congrArg ψ (hι_inj hmap0)
    have h0 : ψ X₀ = 1 := MvPolynomial.eval_X 0
    have h1 : ψ X₁ = 1 := MvPolynomial.eval_X 1
    have h2 : ψ X₂ = 2 := MvPolynomial.eval_X 2
    simp only [map_sub, map_mul, map_zero, h0, h1, h2] at hev; norm_num at hev
  have hn1_ne : ((n : L) - 1) ≠ 0 := by
    have hmap : algebraMap ℚ L ((n : ℚ) - 1) = (n : L) - 1 := by simp
    rw [← hmap, map_ne_zero_iff _ (RingHom.injective (algebraMap ℚ L))]
    have hgt : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (show 1 < n by omega)
    exact sub_ne_zero.mpr hgt.ne'
  have h2_ne : (2 : L) ≠ 0 := by
    have hmap : algebraMap ℚ L 2 = (2 : L) := map_ofNat _ 2
    rw [← hmap, map_ne_zero_iff _ (RingHom.injective (algebraMap ℚ L))]
    exact two_ne_zero
  have hfL_map : fR.map ιRL = X ^ n + C A * X ^ (n - 1) + C B * X + C C₀ := by
    dsimp [fR, A, B, C₀]; simp
  have hmap_discr : ιRL fR.discr =
      (X ^ n + C A * X ^ (n - 1) + C B * X + C C₀).discr := by
    rw [← hfR_monic.discr_map ιRL, hfL_map]
  rw [hmap_discr, discr_quadrinomial_of_isAlgClosed hn hB0 hC0 hCAB hn1_ne h2_ne]
  have hι_inv2 : ιRL inv2 = ((2 : L) ^ (n - 3))⁻¹ := by
    have hmul1 : (2 : R₃) ^ (n - 3) * inv2 = 1 := by
      dsimp [inv2]
      rw [← map_ofNat MvPolynomial.C 2, ← map_pow, ← map_mul,
        mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), map_one]
    have hmulL := congrArg ιRL hmul1
    rw [map_mul, map_pow, map_ofNat, map_one] at hmulL
    exact eq_inv_of_mul_eq_one_right hmulL
  have hι_u : ιRL uR = (2 - (n : L)) * A * B - C₀ * (n : L) := by
    dsimp [uR, A, B, C₀]
    simp only [map_sub, map_mul, map_ofNat, map_natCast]
  have hι_d : ιRL dR = ((2 - (n : L)) * A * B - C₀ * (n : L)) ^ 2 -
      4 * A * B * C₀ * ((n : L) - 1) ^ 2 := by
    dsimp [dR, A, B, C₀]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_natCast, map_one]
    ring
  have hι_even : ∀ k : ℕ, ιRL (evenBinomSum k uR dR) =
      evenBinomSum k ((2 - (n : L)) * A * B - C₀ * (n : L))
        (((2 - (n : L)) * A * B - C₀ * (n : L)) ^ 2 - 4 * A * B * C₀ * ((n : L) - 1) ^ 2) :=
    fun k ↦ by simp [evenBinomSum, hι_u, hι_d]
  dsimp [rhsR]
  simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_ofNat, map_natCast,
    hι_inv2, hι_even, div_eq_inv_mul]
  rfl

/-- Closed-form discriminant formula for the quadrinomial $f(X) = X^n + a X^{n-1} + b X + c$ for
$n > 4$ and $a b c \neq 0$, repairing the two sign transcriptions inside the outer sign bracket. -/
theorem discr_quadrinomial {n : ℕ} (hn : 4 < n) {a b c : ℤ} (habc : a * b * c ≠ 0) :
    ((quadrinomial n a b c).discr : ℚ) =
      (-1 : ℚ) ^ ((n + 2) * (n - 1) / 2) *
        ((n - 1 : ℚ) ^ (n - 1) * (a : ℚ) ^ n * (c : ℚ) ^ (n - 2) +
          (n : ℚ) ^ 2 * (n - 1 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1) * c / a +
          (n - 1 : ℚ) ^ (n - 3) * (b : ℚ) ^ (n - 2) * ((n : ℚ) ^ 2 * c - a * b) ^ 2 / (a : ℚ) ^ 2 -
          n * (n - 1 : ℚ) ^ (n - 3) * (b : ℚ) ^ (n - 2) * ((n : ℚ) ^ 2 * c - a * b) *
            ((n - 2 : ℚ) * a * b + c * n) / (a : ℚ) ^ 2 -
          ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
            (2 * n * (n - 1 : ℚ) ^ 2 * a * b * c *
                ((2 - (n : ℚ)) * a * b - c * n) ^ (n - 3 - 2 * i) *
                (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) ^ i *
                (Nat.choose (n - 3) (2 * i) : ℚ) / 2 ^ (n - 3) +
              ((n : ℚ) ^ 2 * c - a * b) * ((2 - (n : ℚ)) * a * b - c * n) ^ (n - 2 - 2 * i) *
                (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) ^ i *
                (Nat.choose (n - 3) (2 * i) : ℚ) * (n - 2 : ℚ) /
                (2 ^ (n - 3) * (n - 2 - 2 * i : ℚ))) -
          (1 + (-1 : ℚ) ^ n) * ((n : ℚ) ^ 2 * c - a * b) *
            (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) ^ ((n - 2) / 2) /
            2 ^ (n - 2)) := by
  have hn2 : 2 ≤ n := by omega
  have ha_ne : (a : ℚ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (left_ne_zero_of_mul habc)
  have hmap : ((quadrinomial n a b c).discr : ℚ) =
      (X ^ n + C (a : ℚ) * X ^ (n - 1) + C (b : ℚ) * X + C (c : ℚ)).discr := by
    have h1 := (monic_quadrinomial hn2 a b c).discr_map (Int.castRingHom ℚ)
    rw [map_quadrinomial] at h1
    simpa using h1.symm
  rw [hmap, universal_quadrinomial_discr_eq_poly hn (a : ℚ) (b : ℚ) (c : ℚ)]
  set u : ℚ := (2 - (n : ℚ)) * a * b - c * n
  set d : ℚ := ((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2
  have hlead :
      (n - 1 : ℚ) ^ (n - 1) * ((a : ℚ) ^ n * (c : ℚ) ^ (n - 2) + (b : ℚ) ^ n) =
        (n - 1 : ℚ) ^ (n - 1) * (a : ℚ) ^ n * (c : ℚ) ^ (n - 2) +
          (n : ℚ) ^ 2 * (n - 1 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1) * c / a +
          (n - 1 : ℚ) ^ (n - 3) * (b : ℚ) ^ (n - 2) * ((n : ℚ) ^ 2 * c - a * b) ^ 2 / (a : ℚ) ^ 2 -
          n * (n - 1 : ℚ) ^ (n - 3) * (b : ℚ) ^ (n - 2) * ((n : ℚ) ^ 2 * c - a * b) *
            ((n - 2 : ℚ) * a * b + c * n) / (a : ℚ) ^ 2 := by
    have hexp1 : n - 1 = (n - 3) + 2 := by omega
    have hexp2 : n = (n - 2) + 2 := by omega
    have hexp3 : n - 1 = (n - 2) + 1 := by omega
    have hpow_n1 : (n - 1 : ℚ) ^ (n - 1) = (n - 1 : ℚ) ^ (n - 3) * (n - 1 : ℚ) ^ 2 := by
      rw [hexp1, pow_add]
    have hpow_b1 : (b : ℚ) ^ n = (b : ℚ) ^ (n - 2) * (b : ℚ) ^ 2 := by
      nth_rw 1 [hexp2]; rw [pow_add]
    have hpow_b2 : (b : ℚ) ^ (n - 1) = (b : ℚ) ^ (n - 2) * (b : ℚ) := by
      rw [hexp3, pow_add, pow_one]
    rw [mul_add, hpow_b1, hpow_b2]
    nth_rw 2 [hpow_n1]; nth_rw 3 [hpow_n1]
    field_simp; ring
  have hchoose_id : ∀ i ∈ Finset.range ((n - 3) / 2 + 1),
      ((n - 2).choose (2 * i) : ℚ) =
        ((n - 3).choose (2 * i) : ℚ) * (n - 2 : ℚ) / (n - 2 - 2 * i : ℚ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    let m : ℕ := n - 2
    have hm_sub : m - 1 = n - 3 := by omega
    let j : ℕ := m - 1 - 2 * i
    have hj_succ : j + 1 = m - 2 * i := by omega
    have h1 : m.choose (2 * i) = m.choose (j + 1) := by
      rw [hj_succ, Nat.choose_symm (by omega : 2 * i ≤ m)]
    have h2 : (m - 1).choose (2 * i) = (m - 1).choose j := by
      rw [Nat.choose_symm (by omega : 2 * i ≤ m - 1)]
    have hnat : (m - 2 * i) * m.choose (2 * i) = m * (m - 1).choose (2 * i) := by
      rw [h1, h2, ← hj_succ]
      have hsucc := Nat.add_one_mul_choose_eq (m - 1) j
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq] at hsucc
      linarith
    have hden_pos : (0 : ℚ) < (n - 2 - 2 * i : ℚ) := by
      have hltQ : (2 : ℚ) + 2 * (i : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 + 2 * i < n by omega)
      linarith
    rw [eq_div_iff hden_pos.ne']
    have hcast := congrArg (Nat.cast (R := ℚ)) hnat
    have hm_cast : (m : ℚ) = (n - 2 : ℚ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    have hden_cast : ((m - 2 * i : ℕ) : ℚ) = (n - 2 - 2 * i : ℚ) := by
      rw [Nat.cast_sub (by omega : 2 * i ≤ m), hm_cast, Nat.cast_mul, Nat.cast_ofNat]
    rw [Nat.cast_mul, Nat.cast_mul, hm_sub, hm_cast, hden_cast] at hcast
    linarith
  have hP3 :
      2 * n * (n - 1 : ℚ) ^ 2 * a * b * c * evenBinomSum (n - 3) u d / 2 ^ (n - 3) =
        ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
          2 * n * (n - 1 : ℚ) ^ 2 * a * b * c * u ^ (n - 3 - 2 * i) * d ^ i *
            (Nat.choose (n - 3) (2 * i) : ℚ) / 2 ^ (n - 3) := by
    rw [evenBinomSum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hP2_base : ∀ i ∈ Finset.range ((n - 3) / 2 + 1),
      ((n : ℚ) ^ 2 * c - a * b) *
          (((n - 2).choose (2 * i) : ℚ) * u ^ (n - 2 - 2 * i) * d ^ i) * (2 ^ (n - 3))⁻¹ =
        ((n : ℚ) ^ 2 * c - a * b) * u ^ (n - 2 - 2 * i) * d ^ i *
          (Nat.choose (n - 3) (2 * i) : ℚ) * (n - 2 : ℚ) /
          (2 ^ (n - 3) * (n - 2 - 2 * i : ℚ)) := by
    intro i hi
    rw [hchoose_id i hi, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hP2 :
      ((n : ℚ) ^ 2 * c - a * b) * evenBinomSum (n - 2) u d / 2 ^ (n - 3) =
        (∑ i ∈ Finset.range ((n - 3) / 2 + 1),
          ((n : ℚ) ^ 2 * c - a * b) * u ^ (n - 2 - 2 * i) * d ^ i *
            (Nat.choose (n - 3) (2 * i) : ℚ) * (n - 2 : ℚ) /
            (2 ^ (n - 3) * (n - 2 - 2 * i : ℚ))) +
        (1 + (-1 : ℚ) ^ n) * ((n : ℚ) ^ 2 * c - a * b) * d ^ ((n - 2) / 2) / 2 ^ (n - 2) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 3 ≤ k := by omega
      have hdiv1 : (2 * k - 2) / 2 = (2 * k - 3) / 2 + 1 := by omega
      have htop2 : 2 * ((2 * k - 3) / 2 + 1) = 2 * k - 2 := by omega
      have hdiv_top : (2 * k - 3) / 2 + 1 = (2 * k - 2) / 2 := by omega
      have hpow_neg1 : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have h2pow : (2 : ℚ) ^ (2 * k - 2) = (2 : ℚ) ^ (2 * k - 3) * 2 := by
        have hexp : 2 * k - 2 = (2 * k - 3) + 1 := by omega
        rw [hexp, pow_add, pow_one]
      rw [evenBinomSum, hdiv1, Finset.sum_range_succ, mul_add, add_div,
        Finset.mul_sum, div_eq_mul_inv (∑ i ∈ _, _), Finset.sum_mul, Finset.sum_congr rfl hP2_base]
      congr 1
      rw [htop2, hdiv_top, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
        one_mul, hpow_neg1, h2pow]
      field_simp; ring
    · have hdiv_eq : (2 * k + 1 - 2) / 2 = (2 * k + 1 - 3) / 2 := by omega
      have hpow_neg1 : 1 + (-1 : ℚ) ^ (2 * k + 1) = 0 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
      rw [evenBinomSum, hdiv_eq, Finset.mul_sum, div_eq_mul_inv (∑ i ∈ _, _), Finset.sum_mul,
        Finset.sum_congr rfl hP2_base, hpow_neg1, zero_mul, zero_mul, zero_div, add_zero]
  rw [hlead, add_div, hP3, hP2, ← add_assoc, ← Finset.sum_add_distrib]
  ring

/-- Counterexample on the intended domain (`n = 5 > 4`, `a = 1`, `b = 3`, `c = 6`, so `abc ≠ 0`,
`5 ^ 2 = 1 * 25`, `gcd(1, 25) = 1`, and `X^5 + X^4 + 3 X + 6` is irreducible): the discriminant
expression with `+ ∑ ...` inside the outer sign bracket and `- (1 + (-1)^n) ...` outside evaluates
to `-2288277`, whereas the true polynomial discriminant is `2523285`. -/
theorem discr_quadrinomial_unedited_counterexample :
    let n : ℕ := 5
    let a : ℤ := 1
    let b : ℤ := 3
    let c : ℤ := 6
    ((quadrinomial n a b c).discr : ℚ) ≠
      (-1 : ℚ) ^ ((n + 2) * (n - 1) / 2) *
        ((n - 1 : ℚ) ^ (n - 1) * (a : ℚ) ^ n * (c : ℚ) ^ (n - 2) +
          (n : ℚ) ^ 2 * (n - 1 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1) * c / a +
          (n - 1 : ℚ) ^ (n - 3) * (b : ℚ) ^ (n - 2) * ((n : ℚ) ^ 2 * c - a * b) ^ 2 / (a : ℚ) ^ 2 -
          n * (n - 1 : ℚ) ^ (n - 3) * (b : ℚ) ^ (n - 2) * ((n : ℚ) ^ 2 * c - a * b) *
            ((n - 2 : ℚ) * a * b + c * n) / (a : ℚ) ^ 2 +
          ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
            (2 * n * (n - 1 : ℚ) ^ 2 * a * b * c *
                ((2 - (n : ℚ)) * a * b - c * n) ^ (n - 3 - 2 * i) *
                (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) ^ i *
                (Nat.choose (n - 3) (2 * i) : ℚ) / 2 ^ (n - 3) +
              ((n : ℚ) ^ 2 * c - a * b) * ((2 - (n : ℚ)) * a * b - c * n) ^ (n - 2 - 2 * i) *
                (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) ^ i *
                (Nat.choose (n - 3) (2 * i) : ℚ) * (n - 2 : ℚ) /
                (2 ^ (n - 3) * (n - 2 - 2 * i : ℚ)))) -
        (1 + (-1 : ℚ) ^ n) * ((n : ℚ) ^ 2 * c - a * b) *
          (((n - 2 : ℚ) * a * b + c * n) ^ 2 - 4 * a * b * c * (n - 1 : ℚ) ^ 2) ^ ((n - 2) / 2) /
          2 ^ (n - 2) := by
  dsimp only
  rw [discr_quadrinomial (by omega : 4 < 5) (by norm_num : (1 : ℤ) * 3 * 6 ≠ 0)]
  norm_num [Finset.sum_range_succ, Nat.choose]

end Papers.arxiv_2408_14524
