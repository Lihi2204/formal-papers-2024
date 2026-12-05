module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Homogeneous
   Polynomials and the Generalized $q$-Exponential Operator", arXiv:2409.06878,
   https://arxiv.org/abs/2409.06878, DOI: https://doi.org/10.46298/cm.16723. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06878.Defs

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Deformed Homogeneous Polynomials: Properties, Limits, and $q$-Difference Equations

Formalization of Section 4 of Ronald Orozco López, *Deformed homogeneous polynomials and the
deformed $q$-exponential operator* (`arXiv:2409.06878`, Communications in Mathematics 34 (2026),
no. 2, 7), covering:

1. **Specializations and parameter reduction**: specializations to homogeneous and univariate
   Rogers--Szegő polynomials, finite $q$-Pochhammer symbols, homogeneous Stieltjes--Wigert
   polynomials, Exton polynomials (with counterexample and repair for the exponent of $\sqrt{q}$
   and the missing $q^{\binom{n}{2}}$ factor on $\mathrm{h}_n(x \mid q^{-1})$), and the
   $(u, v) \mapsto (1, u v)$ parameter reduction.
2. **Recurrence relations**: left and right Pascal-type recurrences and the additive index
   expansion for $\mathrm{R}_{n + m}(x, y; u \mid q)$ over arbitrary commutative semirings.
3. **Asymptotic limit to the deformed $q$-exponential**: divergence counterexample at $u = x = 1$
   and dominated-convergence proof of
   $\lim_{n \to \infty} \mathrm{R}_n(1, x; u \mid q) = \mathrm{e}_q(x, u)$ for $\lVert q \rVert < 1$
   with $\lVert u \rVert < 1$ or ($\lVert u \rVert \le 1$ and $\lVert x \rVert < 1$).
4. **Deformed basic hypergeometric representations**: general ${}_2\Phi_0$ formula and all five
   specializations ($\mathrm{r}_n$, $\mathrm{h}_n(x \mid q^{-1})$, $(x; q)_n$, $\mathrm{S}_n$, and
   $\mathrm{E}_n$), with counterexamples and repairs for $\mathrm{h}_n(x \mid q^{-1})$,
   $\mathrm{S}_n$, and $\mathrm{E}_n$.
5. **Proportional functional $q$-difference equation**: Chen--Liu lowering for
   $\mathrm{R}_n(1, x; u \mid q)$, the $q$-difference equation, and its expanded equivalence.

## Main declarations

* `deformedHomogPoly₂_one_one`, `rogersSzegoUnivar_inv_cimart_false`,
  `deformedHomogPoly₂_self_self`, `deformedHomogPoly₂_self_self_eq_inv`,
  `deformedHomogPoly₂_one_neg_self`, `deformedHomogPoly₂_stieltjesWigert_eq`,
  `deformedHomogPoly₂_stieltjesWigert_cimart_false`, `deformedHomogPoly₂_stieltjesWigert`,
  `deformedHomogPoly₂_stieltjesWigert_of_norm_lt_one`, `extonPoly_alt_cimart_false`,
  `deformedHomogPoly_sq_eq_sum_sqrt`, `extonPoly_eq_sum_sqrt`,
  `extonPoly_eq_sum_sqrt_of_norm_lt_one`, `deformedHomogPoly₂_eq_mul_deformedHomogPoly`.
* `deformedHomogPoly_succ_left`, `deformedHomogPoly_succ_right`, `deformedHomogPoly_add`.
* `deformedHomogPoly_half_one_one_ge`, `not_tendsto_deformedHomogPoly_at_one`,
  `tendsto_deformedHomogPoly_deformedQExp`.
* `deformedHomogPoly_eq_deformedPhi20`, `deformedHomogPoly_eq_deformedPhi20_of_norm_lt_one`,
  `rogersSzego_eq_deformedPhi20_and_phi20`, `rogersSzegoUnivar_inv_hypergeom_cimart_false`,
  `rogersSzegoUnivar_inv_eq_phi11`, `qPochhammer_eq_deformedPhi20_and_phi21`,
  `homogStieltjesWigert_phi11_cimart_false`, `homogStieltjesWigert_eq_deformedPhi20_and_phi11`,
  `extonPoly_phi42_cimart_false`, `deformedHomogPoly_sq_eq_deformedPhi20_and_phi31`,
  `extonPoly_eq_deformedPhi20_and_phi31`, `extonPoly_eq_deformedPhi20_and_phi31_of_norm_lt_one`.
* `chenLiuDeriv_deformedHomogPoly_one_left`, `deformedHomogPoly_qDiffEq`,
  `deformedHomogPoly_qDiffEq_zpow`, `deformedHomogPoly_qDiffEq_iff`,
  `deformedHomogPoly_qDiffEq_zpow_iff`.

## Source correspondence

* `cimart.tex:418-439`: Section 4.1 (basic properties, specializations, and parameter reduction).
* `cimart.tex:443-474`: Section 4.2 (recurrence relations).
* `cimart.tex:479-494`: Section 4.3 (limit to $\mathrm{e}_q(x, u)$).
* `cimart.tex:500-594`, `cimart.tex:170-176`: Section 4.4 (deformed basic hypergeometric
  representations).
* `cimart.tex:599-622`: Section 4.5 (proportional functional $q$-difference equation).

## Formalization Notes

* `cimart.tex:419` and `cimart.tex:540-552`: missing factor $q^{\binom{n}{2}}$ on
  $\mathrm{h}_n(x \mid q^{-1})$, plus malformed ${}_1\phi_1(q^{-n}, 0; -; q, q y)$ notation.
* `cimart.tex:171-175`, `cimart.tex:421`, and `cimart.tex:572-578`: sign error
  $-q^{n + 1} y / x$ instead of $+q^{n + 1} y / x$ in the ${}_1\phi_1$ representation of
  $\mathrm{S}_n(x, y; q)$ (and $(-x)$ shift relative to standard $\mathrm{S}_n(x; q)$).
* `cimart.tex:430`: $\sqrt{q}^{\binom{n}{2}}$ should be $\sqrt{q}^{\binom{k}{2}}$.
* `cimart.tex:479-484`: hypothesis $0 < \lvert q \rvert < 1$ alone is insufficient without
  growth control on $(u, x)$ (e.g. $\lVert u \rVert < 1$ or
  $\lVert u \rVert \le 1 \land \lVert x \rVert < 1$).
* `cimart.tex:587-593`: ${}_4\phi_2$ representation of $\mathrm{E}_n(x, y; q)$ is false and
  should be ${}_3\phi_1(q^{-n / 2}, -q^{-n / 2}, 0; -q^{1 / 2}; q^{1 / 2}, q^n y / x)$.
-/

public section

namespace Papers.arxiv_2409_06878

section PrivateHelpers

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, choose_two_succ, choose_two_succ, ih]
    ring

private lemma choose_two_sub_add_choose_two {n k : ℕ} (hk : k ≤ n) :
    (n - k).choose 2 + k.choose 2 + k * (n - k) = n.choose 2 := by
  have h := choose_two_add (n - k) k
  rw [Nat.sub_add_cancel hk, mul_comm (n - k) k] at h
  exact h.symm

private lemma two_mul_choose_two_add' (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma choose_two_sub_add_mul {n k : ℕ} (hk : k ≤ n) :
    (n - k).choose 2 + k * (n - 1) = n.choose 2 + k.choose 2 := by
  cases n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  | succ m =>
    have h1 := choose_two_sub_add_choose_two hk
    have h2 : k * (m + 1 - k) + (2 * k.choose 2 + k) = k * m + k := by
      rw [two_mul_choose_two_add', sq, ← mul_add, Nat.sub_add_cancel hk]
      ring
    rw [Nat.add_sub_cancel, ← h1]
    omega

private lemma qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q⁻¹ n k = (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ m =>
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hkn) with rfl | hmn
      · simp
      · have hmn1 : m + 1 ≤ n := hmn
        have hmn0 : m ≤ n := Nat.le_of_lt hmn
        rw [QAnalogue.qBinom_succ_succ q⁻¹ n m, ih hmn1, ih hmn0,
          QAnalogue.qBinom_succ_succ' q n m, Nat.succ_sub_succ_eq_sub]
        have he1 : m + 1 + (m + 1) * (n - (m + 1)) = (m + 1) * (n - m) := by
          have : n - m = 1 + (n - (m + 1)) := by omega
          rw [this]
          ring
        have he2 : m * (n - m) + (n - m) = (m + 1) * (n - m) := by ring
        have hq3 : q ^ (m * (n - m)) ≠ 0 := pow_ne_zero _ hq
        have hq4 : q ^ ((m + 1) * (n - m)) ≠ 0 := pow_ne_zero _ hq
        rw [inv_pow, ← mul_assoc, ← mul_inv, ← pow_add, he1, mul_add]
        congr 1
        field_simp [hq3, hq4]
        rw [← he2, pow_add]
        ring

private lemma qPochhammer_ne_zero_of_le {R : Type*} [CommRing R] [IsDomain R] {a q : R}
    {n k : ℕ} (h : TauCeti.qPochhammer a q n ≠ 0) (hk : k ≤ n) :
    TauCeti.qPochhammer a q k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦
    TauCeti.qPochhammer_ne_zero_iff.mp h j (lt_of_lt_of_le hj hk)

private lemma qBinom_sq_mul_qPochhammer {R : Type*} [CommRing R] (u : R) {n k : ℕ}
    (hkn : k ≤ n) :
    QAnalogue.qBinom (u ^ 2) n k *
        (TauCeti.qPochhammer (-u) u k * TauCeti.qPochhammer (-u) u (n - k)) =
      QAnalogue.qBinom u n k * TauCeti.qPochhammer (-u) u n := by
  let X : Polynomial ℤ := Polynomial.X
  have hnz : ∀ m : ℕ, TauCeti.qPochhammer X X m ≠ 0 := fun m h0 ↦ by
    have hev := congrArg (Polynomial.evalRingHom (0 : ℤ)) h0
    rw [TauCeti.map_qPochhammer] at hev
    simp [X] at hev
  have hmul_nz : TauCeti.qPochhammer X X k * TauCeti.qPochhammer X X (n - k) ≠ 0 :=
    mul_ne_zero (hnz k) (hnz (n - k))
  have hpoly_mul :
      QAnalogue.qBinom (X ^ 2) n k *
          (TauCeti.qPochhammer (-X) X k * TauCeti.qPochhammer (-X) X (n - k)) *
          (TauCeti.qPochhammer X X k * TauCeti.qPochhammer X X (n - k)) =
        QAnalogue.qBinom X n k * TauCeti.qPochhammer (-X) X n *
          (TauCeti.qPochhammer X X k * TauCeti.qPochhammer X X (n - k)) := by
    calc
      QAnalogue.qBinom (X ^ 2) n k *
          (TauCeti.qPochhammer (-X) X k * TauCeti.qPochhammer (-X) X (n - k)) *
          (TauCeti.qPochhammer X X k * TauCeti.qPochhammer X X (n - k))
          = QAnalogue.qBinom (X ^ 2) n k *
              ((TauCeti.qPochhammer X X k * TauCeti.qPochhammer (-X) X k) *
                (TauCeti.qPochhammer X X (n - k) * TauCeti.qPochhammer (-X) X (n - k))) := by
              ring
      _ = QAnalogue.qBinom (X ^ 2) n k *
              (TauCeti.qPochhammer (X ^ 2) (X ^ 2) k *
                TauCeti.qPochhammer (X ^ 2) (X ^ 2) (n - k)) := by
              rw [← QCalculus.qPochhammer_sq_sq X X k, ← QCalculus.qPochhammer_sq_sq X X (n - k)]
      _ = TauCeti.qPochhammer (X ^ 2) (X ^ 2) n :=
              QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer (X ^ 2) hkn
      _ = TauCeti.qPochhammer X X n * TauCeti.qPochhammer (-X) X n :=
              QCalculus.qPochhammer_sq_sq X X n
      _ = QAnalogue.qBinom X n k * (TauCeti.qPochhammer X X k * TauCeti.qPochhammer X X (n - k)) *
              TauCeti.qPochhammer (-X) X n := by
              rw [QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer X hkn]
      _ = QAnalogue.qBinom X n k * TauCeti.qPochhammer (-X) X n *
              (TauCeti.qPochhammer X X k * TauCeti.qPochhammer X X (n - k)) := by ring
  have hpoly := mul_right_cancel₀ hmul_nz hpoly_mul
  have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) u) hpoly
  have hX : Polynomial.eval₂RingHom (Int.castRingHom R) u X = u := Polynomial.eval₂_X _ _
  simpa only [map_mul, map_pow, map_neg, QAnalogue.map_qBinom, TauCeti.map_qPochhammer,
    hX] using hev

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]
  norm_num

private lemma norm_cpow_half_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  have hnorm : ‖q ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by
    rw [← norm_pow, cpow_half_sq]
    exact hq
  by_contra h
  push Not at h
  have h1 : (1 : ℝ) ≤ ‖q ^ (1 / 2 : ℂ)‖ ^ 2 := by nlinarith
  linarith

private lemma qPochhammer_neg_cpow_half_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hlt : ‖(-(q ^ (1 / 2 : ℂ))) * (q ^ (1 / 2 : ℂ)) ^ k‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ']
    exact pow_lt_one₀ (norm_nonneg _) (norm_cpow_half_lt_one hq) (Nat.succ_ne_zero k)
  rw [hk, norm_one] at hlt
  exact (lt_irrefl 1 hlt).elim

private lemma qPochhammer_self_ne_zero_of_norm_lt_one' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer q q n ≠ 0 :=
  QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n

private lemma one_le_qBinom {q : ℝ} (hq : 0 ≤ q) {n k : ℕ} (hkn : k ≤ n) :
    (1 : ℝ) ≤ QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ m =>
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hkn) with rfl | hmn
      · simp
      · rw [QAnalogue.qBinom_succ_succ]
        have h1 := ih (by omega : m ≤ n)
        have h2 : (0 : ℝ) ≤ QAnalogue.qBinom q n (m + 1) :=
          le_trans zero_le_one (ih (by omega : m + 1 ≤ n))
        nlinarith [pow_nonneg hq (m + 1)]

private lemma extonPoly_eq_deformedHomogPoly (x y q : ℂ) (n : ℕ) :
    extonPoly x y q n = deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q n := by
  rw [extonPoly_def, deformedHomogPoly_def]

private lemma deformedBasicHypergeom_phi20_eq_sum_range {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 0) (n : ℕ) (u z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q u z =
      ∑ k ∈ Finset.range (n + 1),
        u ^ (k.choose 2) *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k) *
          ((-1 : 𝕜) ^ k * q ^ (k.choose 2))⁻¹ * z ^ k := by
  rw [QCalculus.deformedBasicHypergeom_def, tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]
    have hexp : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = (-1 : ℤ) := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      inv_pow, hexp, zpow_neg_one]
    ring
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [QCalculus.deformedBasicHypergeomTerm_def,
      QCalculus.basicHypergeomTerm_eq_zero_of_lt ![] hq z hk 0 (by simp [inv_pow]), mul_zero]

private lemma deformedPhi20_sq_eq_phi11 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : q ≠ 0)
    (n : ℕ) (z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ 2) z =
      QCalculus.phi11 (q⁻¹ ^ n) 0 q z := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.phi11_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def]
  simp only [Fin.prod_univ_two, Fin.prod_univ_zero, Fin.prod_univ_one]
  have he1 : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = (-1 : ℤ) := rfl
  have he2 : ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
    mul_one, he1, he2, zpow_neg_one, zpow_one]
  have hneg : (-1 : 𝕜) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hch : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq
  have hsq1 : ((-1 : 𝕜) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hneg_inv : ((-1 : 𝕜) ^ k)⁻¹ = (-1 : 𝕜) ^ k :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, hsq1])
  have hcoeff :
      (q ^ 2) ^ (k.choose 2) * ((-1 : 𝕜) ^ k * q ^ (k.choose 2))⁻¹ =
        (-1 : 𝕜) ^ k * q ^ (k.choose 2) := by
    rw [← pow_mul q 2, two_mul, pow_add, mul_inv, hneg_inv]
    calc
      q ^ k.choose 2 * q ^ k.choose 2 * ((-1 : 𝕜) ^ k * (q ^ k.choose 2)⁻¹)
          = (-1 : 𝕜) ^ k * q ^ k.choose 2 * (q ^ k.choose 2 * (q ^ k.choose 2)⁻¹) := by ring
      _ = (-1 : 𝕜) ^ k * q ^ k.choose 2 := by rw [mul_inv_cancel₀ hch, mul_one]
  calc
    (q ^ 2) ^ k.choose 2 *
        (TauCeti.qPochhammer (q⁻¹ ^ n) q k / TauCeti.qPochhammer q q k *
          ((-1 : 𝕜) ^ k * q ^ k.choose 2)⁻¹ * z ^ k)
        = (TauCeti.qPochhammer (q⁻¹ ^ n) q k / TauCeti.qPochhammer q q k) *
            ((q ^ 2) ^ k.choose 2 * ((-1 : 𝕜) ^ k * q ^ k.choose 2)⁻¹) * z ^ k := by ring
    _ = TauCeti.qPochhammer (q⁻¹ ^ n) q k / TauCeti.qPochhammer q q k *
          ((-1 : 𝕜) ^ k * q ^ k.choose 2) * z ^ k := by rw [hcoeff]

end PrivateHelpers

section BasicPropertiesAndSpecializations

/-- Specialization at `(u, v) = (1, 1)`:
$\mathrm{R}_n(x, y; 1, 1 \mid q) = \mathrm{r}_n(x, y \mid q)$. -/
theorem deformedHomogPoly₂_one_one {R : Type*} [CommRing R] (x y q : R) (n : ℕ) :
    deformedHomogPoly₂ x y 1 1 q n = QCalculus.rogersSzego n q x y := by
  rw [deformedHomogPoly₂_one_left, deformedHomogPoly_one_mid]

/-- Counterexample refuting the missing factor $q^{\binom{n}{2}}$ in the identity
$\mathrm{R}_n(1, x; q, q \mid q) = \mathrm{h}_n(x \mid q^{-1})$: at $n = 2, x = 1, q = 2$,
$\mathrm{R}_2(1, 1; 2, 2 \mid 2) = 7 \ne 7 / 2 = \mathrm{h}_2(1 \mid 1 / 2)$. -/
theorem rogersSzegoUnivar_inv_cimart_false :
    deformedHomogPoly₂ (1 : ℚ) 1 2 2 2 2 ≠ rogersSzegoUnivar 1 2⁻¹ 2 := by
  rw [deformedHomogPoly₂_def, rogersSzegoUnivar_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [QAnalogue.qBinom_succ_succ]
  norm_num

/-- Repaired expansion for $\mathrm{R}_n(1, x; q, q \mid q)$ over a field `K` with $q \ne 0$:
$\mathrm{R}_n(1, x; q, q \mid q) = q^{\binom{n}{2}} \sum_{k=0}^n \binom{n}{k}_q q^{k(k-n)} x^k$. -/
theorem deformedHomogPoly₂_self_self {K : Type*} [Field K] (x : K) {q : K} (hq : q ≠ 0)
    (n : ℕ) :
    deformedHomogPoly₂ (1 : K) x q q q n =
      q ^ (n.choose 2) *
        ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (q ^ (k * (n - k)))⁻¹ * x ^ k := by
  rw [deformedHomogPoly₂_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : (n - k).choose 2 + k.choose 2 + k * (n - k) = n.choose 2 :=
    choose_two_sub_add_choose_two hkn
  have hpow : q ^ (k * (n - k)) ≠ 0 := pow_ne_zero _ hq
  rw [one_pow, mul_one]
  calc
    QAnalogue.qBinom q n k * q ^ ((n - k).choose 2) * q ^ (k.choose 2) * x ^ k
        = QAnalogue.qBinom q n k * (q ^ ((n - k).choose 2) * q ^ (k.choose 2) *
            q ^ (k * (n - k))) * (q ^ (k * (n - k)))⁻¹ * x ^ k := by
          field_simp [hpow]
    _ = q ^ (n.choose 2) * (QAnalogue.qBinom q n k * (q ^ (k * (n - k)))⁻¹ * x ^ k) := by
          rw [← pow_add, ← pow_add, hexp]; ring

/-- Repaired specialization relating $\mathrm{R}_n(1, x; q, q \mid q)$ to the inverse-base
univariate Rogers--Szegő polynomial over any field `K` with $q \ne 0$:
$\mathrm{R}_n(1, x; q, q \mid q) = q^{\binom{n}{2}} \mathrm{h}_n(x \mid q^{-1})$. -/
theorem deformedHomogPoly₂_self_self_eq_inv {K : Type*} [Field K] (x : K) {q : K} (hq : q ≠ 0)
    (n : ℕ) :
    deformedHomogPoly₂ (1 : K) x q q q n = q ^ (n.choose 2) * rogersSzegoUnivar x q⁻¹ n := by
  rw [deformedHomogPoly₂_self_self x hq n, rogersSzegoUnivar_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [qBinom_inv hq hkn]
  ring

/-- Specialization to the finite $q$-Pochhammer symbol over any commutative ring `R`:
$\mathrm{R}_n(1, -x; 1, q \mid q) = (x; q)_n$. -/
theorem deformedHomogPoly₂_one_neg_self {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    deformedHomogPoly₂ (1 : R) (-x) 1 q q n = TauCeti.qPochhammer x q n := by
  rw [deformedHomogPoly₂_one_left, ← cauchyPoly_eq_deformedHomogPoly, cauchyPoly_one_left]

/-- Algebraic specialization to the homogeneous Stieltjes--Wigert polynomial over any commutative
semiring `R`: $\mathrm{R}_n(1, q x; 1, q^2 \mid q) = \mathrm{S}_n(1, x; q)$. -/
theorem deformedHomogPoly₂_stieltjesWigert_eq {R : Type*} [CommSemiring R] (x q : R) (n : ℕ) :
    deformedHomogPoly₂ (1 : R) (q * x) 1 (q ^ 2) q n = homogStieltjesWigert 1 x q n := by
  rw [deformedHomogPoly₂_one_left, homogStieltjesWigert_eq_deformedHomogPoly]

/-- Counterexample refuting the sign of $x$ in the specialization to the classical
Stieltjes--Wigert polynomial: at $n = 1, x = 1, q = 1 / 2$,
$\mathrm{R}_1(1, 1/2; 1, 1/4 \mid 1/2) = 3 / 2 \ne 1 / 2 = (1/2; 1/2)_1 S_1(1; 1/2)$. -/
theorem deformedHomogPoly₂_stieltjesWigert_cimart_false :
    deformedHomogPoly₂ (1 : ℝ) (1 / 2 * 1) 1 ((1 / 2) ^ 2) (1 / 2) 1 ≠
      TauCeti.qPochhammer (1 / 2) (1 / 2) 1 * QCalculus.stieltjesWigert 1 (1 / 2) 1 := by
  rw [deformedHomogPoly₂_one, QCalculus.stieltjesWigert_one (by norm_num) (by norm_num),
    TauCeti.qPochhammer_one]
  norm_num

/-- Repaired specialization relating $\mathrm{R}_n(1, q x; 1, q^2 \mid q)$ to
$(q; q)_n \mathrm{S}_n(-x; q)$ over any normed field `𝕜` with $q \ne 0$ and $(q; q)_n \ne 0$. -/
theorem deformedHomogPoly₂_stieltjesWigert {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : q ≠ 0)
    (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    deformedHomogPoly₂ (1 : 𝕜) (q * x) 1 (q ^ 2) q n =
      TauCeti.qPochhammer q q n * QCalculus.stieltjesWigert n q (-x) := by
  rw [deformedHomogPoly₂_stieltjesWigert_eq, homogStieltjesWigert_one_left hq n hqq x]

/-- Specialization relating $\mathrm{R}_n(1, q x; 1, q^2 \mid q)$ to
$(q; q)_n \mathrm{S}_n(-x; q)$ when $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem deformedHomogPoly₂_stieltjesWigert_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) (x : 𝕜) :
    deformedHomogPoly₂ (1 : 𝕜) (q * x) 1 (q ^ 2) q n =
      TauCeti.qPochhammer q q n * QCalculus.stieltjesWigert n q (-x) :=
  deformedHomogPoly₂_stieltjesWigert hq0 n (qPochhammer_self_ne_zero_of_norm_lt_one' hq1 n) x

/-- Counterexample refuting the $\sqrt{q}^{\binom{n}{2}}$ exponent in the alternating
$\sqrt{q}$-binomial representation of $\mathrm{E}_n(x, y; q)$: at $n = 2, x = 1, y = 0, q = 1 / 4$,
the published expression equals $1 / 2 \ne 1 = \mathrm{E}_2(1, 0; 1 / 4)$. -/
theorem extonPoly_alt_cimart_false :
    (∑ k ∈ Finset.range (2 + 1),
      QAnalogue.qBinom ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) 2 k *
        (TauCeti.qPochhammer (-((1 / 4 : ℂ) ^ (1 / 2 : ℂ))) ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) 2 /
          (TauCeti.qPochhammer (-((1 / 4 : ℂ) ^ (1 / 2 : ℂ))) ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) k *
            TauCeti.qPochhammer (-((1 / 4 : ℂ) ^ (1 / 2 : ℂ)))
              ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) (2 - k))) *
        ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ (Nat.choose 2 2) * (1 : ℂ) ^ (2 - k) * (0 : ℂ) ^ k) ≠
      extonPoly 1 0 (1 / 4) 2 := by
  have hhalf : (1 / 4 : ℂ) ^ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hr : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hr]
  have hR : extonPoly (1 : ℂ) 0 (1 / 4) 2 = 1 := by
    rw [extonPoly_eq_deformedHomogPoly, deformedHomogPoly_zero_right, one_pow]
  rw [hhalf, hR, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero,
    TauCeti.qPochhammer_succ, Nat.choose_self, pow_one, pow_zero, one_mul, mul_one, mul_zero,
    add_zero]
  norm_num

/-- General square-root base-change identity over any field `K` with `sqq ^ 2 = q` and
`(-sqq; sqq)_n ≠ 0`:
$\mathrm{R}_n(x, y; u_{\mathrm{sq}} \mid q) = \sum_{k=0}^n \binom{n}{k}_{u_{\mathrm{sq}}}
\frac{(-u_{\mathrm{sq}}; u_{\mathrm{sq}})_n}{(-u_{\mathrm{sq}}; u_{\mathrm{sq}})_k
(-u_{\mathrm{sq}}; u_{\mathrm{sq}})_{n - k}} u_{\mathrm{sq}}^{\binom{k}{2}} x^{n - k} y^k$. -/
theorem deformedHomogPoly_sq_eq_sum_sqrt {K : Type*} [Field K] (x y : K) {q sqq : K}
    (hsq : sqq ^ 2 = q) (n : ℕ) (hns : TauCeti.qPochhammer (-sqq) sqq n ≠ 0) :
    deformedHomogPoly x y sqq q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom sqq n k *
          (TauCeti.qPochhammer (-sqq) sqq n /
            (TauCeti.qPochhammer (-sqq) sqq k * TauCeti.qPochhammer (-sqq) sqq (n - k))) *
          sqq ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [deformedHomogPoly_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk0 := qPochhammer_ne_zero_of_le hns hkn
  have hnk0 := qPochhammer_ne_zero_of_le hns (Nat.sub_le n k)
  have hbinom := qBinom_sq_mul_qPochhammer sqq hkn
  rw [hsq] at hbinom
  have hq : QAnalogue.qBinom q n k = QAnalogue.qBinom sqq n k *
      (TauCeti.qPochhammer (-sqq) sqq n /
        (TauCeti.qPochhammer (-sqq) sqq k * TauCeti.qPochhammer (-sqq) sqq (n - k))) := by
    rw [eq_div_of_mul_eq (mul_ne_zero hk0 hnk0) hbinom]
    ring
  rw [hq]

/-- Repaired square-root expansion for `extonPoly x y q n` when `(-q^{1/2}; q^{1/2})_n ≠ 0`:
$\mathrm{E}_n(x, y; q) = \sum_{k=0}^n \binom{n}{k}_{\sqrt{q}}
\frac{(-\sqrt{q}; \sqrt{q})_n}{(-\sqrt{q}; \sqrt{q})_k (-\sqrt{q}; \sqrt{q})_{n - k}}
\sqrt{q}^{\binom{k}{2}} x^{n - k} y^k$. -/
theorem extonPoly_eq_sum_sqrt (x y q : ℂ) (n : ℕ)
    (hns : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n ≠ 0) :
    extonPoly x y q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q ^ (1 / 2 : ℂ)) n k *
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n /
            (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) k *
              TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) (n - k))) *
          (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [extonPoly_eq_deformedHomogPoly]
  exact deformedHomogPoly_sq_eq_sum_sqrt x y (cpow_half_sq q) n hns

/-- Repaired square-root expansion for `extonPoly x y q n` when `‖q‖ < 1`. -/
theorem extonPoly_eq_sum_sqrt_of_norm_lt_one (x y : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    extonPoly x y q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q ^ (1 / 2 : ℂ)) n k *
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) n /
            (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) k *
              TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) (n - k))) *
          (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) * x ^ (n - k) * y ^ k :=
  extonPoly_eq_sum_sqrt x y q n (qPochhammer_neg_cpow_half_ne_zero hq n)

/-- Parameter reduction over any field `K` with $u \ne 0$:
$\mathrm{R}_n(x, y; u, v \mid q) = u^{\binom{n}{2}} \mathrm{R}_n(x, u^{1 - n} y; u v \mid q)$. -/
theorem deformedHomogPoly₂_eq_mul_deformedHomogPoly {K : Type*} [Field K] (x y : K) {u : K}
    (hu : u ≠ 0) (v q : K) (n : ℕ) :
    deformedHomogPoly₂ x y u v q n =
      u ^ (n.choose 2) * deformedHomogPoly x ((u ^ (n - 1))⁻¹ * y) (u * v) q n := by
  rw [deformedHomogPoly₂_def, deformedHomogPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : (n - k).choose 2 + k * (n - 1) = n.choose 2 + k.choose 2 :=
    choose_two_sub_add_mul hkn
  have hpow : u ^ (k * (n - 1)) ≠ 0 := pow_ne_zero _ hu
  rw [mul_pow, mul_pow, inv_pow, ← pow_mul u (n - 1) k, mul_comm (n - 1) k]
  calc
    QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) * x ^ (n - k) * y ^ k
        = QAnalogue.qBinom q n k * (u ^ ((n - k).choose 2) * u ^ (k * (n - 1))) *
            (u ^ (k * (n - 1)))⁻¹ * v ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
          field_simp [hpow]
    _ = u ^ (n.choose 2) * (QAnalogue.qBinom q n k * (u ^ (k.choose 2) * v ^ (k.choose 2)) *
            x ^ (n - k) * ((u ^ (k * (n - 1)))⁻¹ * y ^ k)) := by
          rw [← pow_add, hexp, pow_add]; ring

end BasicPropertiesAndSpecializations

section RecurrenceRelations

variable {R : Type*} [CommSemiring R]

/-- Left Pascal-type recurrence relation over any commutative semiring `R`:
$\mathrm{R}_{n + 1}(x, y; u \mid q) = x \mathrm{R}_n(x, q y; u \mid q) +
y \mathrm{R}_n(x, u y; u \mid q)$. -/
theorem deformedHomogPoly_succ_left (x y u q : R) (n : ℕ) :
    deformedHomogPoly x y u q (n + 1) =
      x * deformedHomogPoly x (q * y) u q n + y * deformedHomogPoly x (u * y) u q n := by
  rw [deformedHomogPoly_def, Finset.sum_range_succ' _ (n + 1)]
  simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero, one_mul,
    mul_one]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q (n + 1) (k + 1) * u ^ ((k + 1).choose 2) *
            x ^ (n + 1 - (k + 1)) * y ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) * u ^ ((k + 1).choose 2) *
            x ^ (n - k) * y ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * u ^ ((k + 1).choose 2) * x ^ (n - k) * y ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QAnalogue.qBinom_succ_succ, Nat.succ_sub_succ_eq_sub]
    ring
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) * u ^ ((k + 1).choose 2) *
            x ^ (n - k) * y ^ (k + 1)) + x ^ (n + 1) =
        x * deformedHomogPoly x (q * y) u q n := by
    rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
      mul_zero, zero_mul, zero_mul, zero_mul, add_zero, deformedHomogPoly_def, Finset.mul_sum,
      Finset.sum_range_succ' _ n]
    simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero, one_mul,
      mul_one, ← pow_succ']
    refine congrArg (· + x ^ (n + 1)) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    have hxpow : x * x ^ (n - (k + 1)) = x ^ (n - k) := by
      rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
    rw [mul_pow, ← hxpow]
    ring
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * u ^ ((k + 1).choose 2) * x ^ (n - k) * y ^ (k + 1)) =
        y * deformedHomogPoly x (u * y) u q n := by
    rw [deformedHomogPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [choose_two_succ, pow_add, mul_pow, pow_succ' y k]
    ring
  rw [hsplit, add_right_comm, h1, h2]

/-- Right Pascal-type recurrence relation over any commutative semiring `R`:
$\mathrm{R}_{n + 1}(x, y; u \mid q) = x \mathrm{R}_n(x, y; u \mid q) +
y \mathrm{R}_n(q x, u y; u \mid q)$. -/
theorem deformedHomogPoly_succ_right (x y u q : R) (n : ℕ) :
    deformedHomogPoly x y u q (n + 1) =
      x * deformedHomogPoly x y u q n + y * deformedHomogPoly (q * x) (u * y) u q n := by
  rw [deformedHomogPoly_def, Finset.sum_range_succ' _ (n + 1)]
  simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero, one_mul,
    mul_one]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q (n + 1) (k + 1) * u ^ ((k + 1).choose 2) *
            x ^ (n + 1 - (k + 1)) * y ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n (k + 1) * u ^ ((k + 1).choose 2) *
            x ^ (n - k) * y ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          q ^ (n - k) * QAnalogue.qBinom q n k * u ^ ((k + 1).choose 2) *
            x ^ (n - k) * y ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QAnalogue.qBinom_succ_succ', Nat.succ_sub_succ_eq_sub]
    ring
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n (k + 1) * u ^ ((k + 1).choose 2) *
            x ^ (n - k) * y ^ (k + 1)) + x ^ (n + 1) =
        x * deformedHomogPoly x y u q n := by
    rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
      zero_mul, zero_mul, zero_mul, add_zero, deformedHomogPoly_def, Finset.mul_sum,
      Finset.sum_range_succ' _ n]
    simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero, one_mul,
      mul_one, ← pow_succ']
    refine congrArg (· + x ^ (n + 1)) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    have hxpow : x * x ^ (n - (k + 1)) = x ^ (n - k) := by
      rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
    rw [← hxpow]
    ring
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
          q ^ (n - k) * QAnalogue.qBinom q n k * u ^ ((k + 1).choose 2) *
            x ^ (n - k) * y ^ (k + 1)) =
        y * deformedHomogPoly (q * x) (u * y) u q n := by
    rw [deformedHomogPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [choose_two_succ, pow_add, mul_pow, mul_pow, pow_succ' y k]
    ring
  rw [hsplit, add_right_comm, h1, h2]

/-- Additive index expansion over any commutative semiring `R`:
$\mathrm{R}_{n + m}(x, y; u \mid q) = \sum_{k=0}^m \binom{m}{k}_q u^{\binom{k}{2}} x^{m - k} y^k
\mathrm{R}_n(x, q^{m - k} u^k y; u \mid q)$. -/
theorem deformedHomogPoly_add (x y u q : R) (n m : ℕ) :
    deformedHomogPoly x y u q (n + m) =
      ∑ k ∈ Finset.range (m + 1),
        QAnalogue.qBinom q m k * u ^ (k.choose 2) * x ^ (m - k) * y ^ k *
          deformedHomogPoly x (q ^ (m - k) * u ^ k * y) u q n := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, deformedHomogPoly_succ_left, ih (q * y), ih (u * y), Finset.mul_sum,
      Finset.mul_sum]
    have hs1 :
        (∑ k ∈ Finset.range (m + 1),
            x * (QAnalogue.qBinom q m k * u ^ (k.choose 2) * x ^ (m - k) * (q * y) ^ k *
              deformedHomogPoly x (q ^ (m - k) * u ^ k * (q * y)) u q n)) =
          x ^ (m + 1) * deformedHomogPoly x (q ^ (m + 1) * y) u q n +
            ∑ k ∈ Finset.range m,
              q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) *
                x ^ (m - k) * y ^ (k + 1) *
                deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n := by
      rw [Finset.sum_range_succ' _ m, add_comm]
      simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero,
        one_mul, mul_one]
      have h0 :
          x * (x ^ m * deformedHomogPoly x (q ^ m * (q * y)) u q n) =
            x ^ (m + 1) * deformedHomogPoly x (q ^ (m + 1) * y) u q n := by
        rw [← mul_assoc, ← pow_succ',
          show q ^ m * (q * y) = q ^ (m + 1) * y by rw [pow_succ']; ring]
      rw [h0]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      have hxm : x * x ^ (m - (k + 1)) = x ^ (m - k) := by
        rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
      have hqm : q ^ (m - (k + 1)) * u ^ (k + 1) * (q * y) = q ^ (m - k) * u ^ (k + 1) * y := by
        rw [show q ^ (m - (k + 1)) * u ^ (k + 1) * (q * y) =
            (q * q ^ (m - (k + 1))) * u ^ (k + 1) * y by ring,
          ← pow_succ', show m - (k + 1) + 1 = m - k by omega]
      rw [hqm, mul_pow]
      calc
        x * (QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) * x ^ (m - (k + 1)) *
              (q ^ (k + 1) * y ^ (k + 1)) *
              deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n)
            = q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) *
                (x * x ^ (m - (k + 1))) * y ^ (k + 1) *
                deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n := by ring
        _ = _ := by rw [hxm]
    have hs2 :
        (∑ k ∈ Finset.range (m + 1),
            y * (QAnalogue.qBinom q m k * u ^ (k.choose 2) * x ^ (m - k) * (u * y) ^ k *
              deformedHomogPoly x (q ^ (m - k) * u ^ k * (u * y)) u q n)) =
          ∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m k * u ^ ((k + 1).choose 2) * x ^ (m - k) * y ^ (k + 1) *
              deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show q ^ (m - k) * u ^ k * (u * y) = q ^ (m - k) * u ^ (k + 1) * y by
          rw [pow_succ']; ring,
        choose_two_succ, pow_add, mul_pow, pow_succ' y k]
      ring
    have hrhs :
        (∑ k ∈ Finset.range (m + 1 + 1),
            QAnalogue.qBinom q (m + 1) k * u ^ (k.choose 2) * x ^ (m + 1 - k) * y ^ k *
              deformedHomogPoly x (q ^ (m + 1 - k) * u ^ k * y) u q n) =
          x ^ (m + 1) * deformedHomogPoly x (q ^ (m + 1) * y) u q n +
            ((∑ k ∈ Finset.range m,
                q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) *
                  x ^ (m - k) * y ^ (k + 1) *
                  deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n) +
              (∑ k ∈ Finset.range (m + 1),
                QAnalogue.qBinom q m k * u ^ ((k + 1).choose 2) * x ^ (m - k) * y ^ (k + 1) *
                  deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n)) := by
      rw [Finset.sum_range_succ' _ (m + 1), add_comm]
      simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero,
        one_mul, mul_one]
      congr 1
      have hpad :
          (∑ k ∈ Finset.range (m + 1),
              q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) *
                x ^ (m - k) * y ^ (k + 1) *
                deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n) =
            ∑ k ∈ Finset.range m,
              q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) *
                x ^ (m - k) * y ^ (k + 1) *
                deformedHomogPoly x (q ^ (m - k) * u ^ (k + 1) * y) u q n := by
        rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
          mul_zero, zero_mul, zero_mul, zero_mul, zero_mul, add_zero]
      rw [← hpad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [QAnalogue.qBinom_succ_succ, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hs1, hs2, hrhs]
    ring

end RecurrenceRelations

section DeformedQExpLimit

/-- Lower bound $\mathrm{R}_n(1, 1; 1 \mid 1 / 2) \ge n + 1$ showing unboundedness when
$\lVert u \rVert = \lVert x \rVert = 1$. -/
theorem deformedHomogPoly_half_one_one_ge (n : ℕ) :
    (n + 1 : ℝ) ≤ deformedHomogPoly (1 : ℝ) 1 1 (1 / 2) n := by
  rw [deformedHomogPoly_def]
  calc
    (n + 1 : ℝ) = ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom (1 / 2 : ℝ) n k * (1 : ℝ) ^ (k.choose 2) * 1 ^ (n - k) * 1 ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simpa using one_le_qBinom (by norm_num : (0 : ℝ) ≤ 1 / 2) hkn

/-- Counterexample refuting the unguarded limit claim $\lim_{n \to \infty} \mathrm{R}_n(1, x; u
\mid q) = \mathrm{e}_q(x, u)$ under $0 < \lvert q \rvert < 1$ alone: at $q = 1 / 2, u = 1,
x = 1$, $\mathrm{R}_n(1, 1; 1 \mid 1 / 2) \ge n + 1$ diverges and converges to no limit `L`. -/
theorem not_tendsto_deformedHomogPoly_at_one (L : ℝ) :
    ¬ Filter.Tendsto (fun n ↦ deformedHomogPoly (1 : ℝ) 1 1 (1 / 2) n) Filter.atTop (nhds L) := by
  intro hlim
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds L zero_lt_one))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) L)
  have hn1 : N ≤ n := by
    have : (N : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    exact Nat.le_of_lt (Nat.cast_lt.mp this)
  have hball := hN n hn1
  rw [Real.dist_eq, abs_lt] at hball
  have hge := deformedHomogPoly_half_one_one_ge n
  have : L < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  linarith

/-- Repaired limit theorem over any complete normed field `𝕜`: for $\lVert q \rVert < 1$ and
either $\lVert u \rVert < 1$ or ($\lVert u \rVert \le 1$ and $\lVert x \rVert < 1$),
$\lim_{n \to \infty} \mathrm{R}_n(1, x; u \mid q) = \mathrm{e}_q(x, u)$. -/
theorem tendsto_deformedHomogPoly_deformedQExp {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u x : 𝕜} (hq : ‖q‖ < 1) (hux : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖x‖ < 1)) :
    Filter.Tendsto (fun n ↦ deformedHomogPoly 1 x u q n) Filter.atTop
      (nhds (QCalculus.deformedQExp q u x)) := by
  let f : ℕ → ℕ → 𝕜 := fun n k ↦
    if k ≤ n then QAnalogue.qBinom q n k * u ^ (k.choose 2) * x ^ k else 0
  have hf_sum : ∀ n : ℕ, ∑' k : ℕ, f n k = deformedHomogPoly 1 x u q n := fun n ↦ by
    rw [deformedHomogPoly_def, tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, one_pow, mul_one]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hk)]
  have hf_lim : ∀ k : ℕ,
      Filter.Tendsto (fun n ↦ f n k) Filter.atTop (nhds (QCalculus.deformedQExpTerm q u x k)) := by
    intro k
    have hq_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have hsub : Filter.Tendsto (fun n : ℕ ↦ n - k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun n hn ↦ by omega⟩
    have hden_ne : TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf q q ≠ 0 :=
      mul_ne_zero hqk_ne hq_inf
    have hbin : Filter.Tendsto (fun n : ℕ ↦ QAnalogue.qBinom q n k) Filter.atTop
        (nhds (TauCeti.qPochhammer q q k)⁻¹) := by
      have hrat :
          Filter.Tendsto
            (fun n : ℕ ↦
              TauCeti.qPochhammer q q n /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)))
            Filter.atTop
            (nhds (TauCeti.qPochhammerInf q q /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf q q))) :=
        (TauCeti.tendsto_qPochhammer hq q).div
          (tendsto_const_nhds.mul ((TauCeti.tendsto_qPochhammer hq q).comp hsub)) hden_ne
      have hlim_eq :
          TauCeti.qPochhammerInf q q /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf q q) =
            (TauCeti.qPochhammer q q k)⁻¹ := by
        field_simp [hq_inf, hqk_ne]
      rw [hlim_eq] at hrat
      refine hrat.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k] with n hn
      exact (QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hn).symm
    have hterm :
        Filter.Tendsto (fun n : ℕ ↦ QAnalogue.qBinom q n k * u ^ (k.choose 2) * x ^ k)
          Filter.atTop (nhds (QCalculus.deformedQExpTerm q u x k)) := by
      have hlim_val :
          (TauCeti.qPochhammer q q k)⁻¹ * u ^ (k.choose 2) * x ^ k =
            QCalculus.deformedQExpTerm q u x k := by
        rw [QCalculus.deformedQExpTerm_def, div_eq_mul_inv]
        ring
      rw [← hlim_val]
      exact (hbin.mul_const (u ^ (k.choose 2))).mul_const (x ^ k)
    refine hterm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  let C : ℝ :=
    (2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
      Real.exp (‖q‖ / (1 - ‖q‖))
  have hC_nn : 0 ≤ C := by positivity
  have hsum_bound :
      Summable fun k : ℕ ↦ C * ‖QCalculus.deformedQExpTerm q u x k‖ :=
    (QCalculus.summable_norm_deformedQExpTerm hq hux).mul_left C
  have hbound : ∀ᶠ n in Filter.atTop, ∀ k : ℕ,
      ‖f n k‖ ≤ C * ‖QCalculus.deformedQExpTerm q u x k‖ := by
    refine Filter.Eventually.of_forall fun n k ↦ ?_
    by_cases hkn : k ≤ n
    · have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
      have hnb := QCalculus.norm_qBinom_le hq n k
      have hnp := QCalculus.norm_qPochhammer_le_exp q hq k
      have heq : ‖u ^ (k.choose 2) * x ^ k‖ =
          ‖TauCeti.qPochhammer q q k‖ * ‖QCalculus.deformedQExpTerm q u x k‖ := by
        rw [QCalculus.deformedQExpTerm_def, ← norm_mul]
        congr 1
        field_simp [hqk_ne]
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, mul_assoc, norm_mul, heq, ← mul_assoc]
      have hprod : ‖QAnalogue.qBinom q n k‖ * ‖TauCeti.qPochhammer q q k‖ ≤ C :=
        mul_le_mul hnb hnp (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    · dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn, norm_zero]
      exact mul_nonneg hC_nn (norm_nonneg _)
  have hlim := tendsto_tsum_of_dominated_convergence hsum_bound hf_lim hbound
  rw [QCalculus.deformedQExp_eq_tsum]
  exact hlim.congr hf_sum

end DeformedQExpLimit

section HypergeometricRepresentations

/-- General deformed basic hypergeometric representation over any normed field `𝕜` with
$q \ne 0$, $x \ne 0$, and $(q; q)_n \ne 0$:
$\mathrm{R}_n(x, y; u \mid q) = x^n {}_2\Phi_0(q^{-n}, 0; -; q, u, q^n y / x)$. -/
theorem deformedHomogPoly_eq_deformedPhi20 {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜} (hq : q ≠ 0)
    (hx : x ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) (y u : 𝕜) :
    deformedHomogPoly x y u q n =
      x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q u (q ^ n * y / x) := by
  rw [deformedHomogPoly_def, deformedBasicHypergeom_phi20_eq_sum_range hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk := qPochhammer_ne_zero_of_le hqq hkn
  have hqnk := qPochhammer_ne_zero_of_le hqq (Nat.sub_le n k)
  rw [QCalculus.qPochhammer_inv_pow_eq hq hkn hqnk,
    QCalculus.qBinom_eq_qPochhammer_div hkn hqk hqnk]
  have hneg : (-1 : 𝕜) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hqch : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq
  have hqnk_pow : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hxnk : x ^ (n - k) * x ^ k = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  have hqpow : (q ^ n) ^ k = q ^ (n * k) := by rw [← pow_mul]
  rw [div_pow, mul_pow, hqpow, ← hxnk]
  field_simp [hx, hqk, hqnk, hneg, hqch, hqnk_pow]

/-- Deformed basic hypergeometric representation when $q \ne 0$, $\lVert q \rVert < 1$, and
$x \ne 0$. -/
theorem deformedHomogPoly_eq_deformedPhi20_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) (n : ℕ) (y u : 𝕜) :
    deformedHomogPoly x y u q n =
      x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q u (q ^ n * y / x) :=
  deformedHomogPoly_eq_deformedPhi20 hq0 hx n (qPochhammer_self_ne_zero_of_norm_lt_one' hq1 n) y u

/-- Specialization 1: ${}_2\Phi_0$ and ${}_2\phi_0$ representations of the homogeneous
Rogers--Szegő polynomial $\mathrm{r}_n(x, y \mid q)$. -/
theorem rogersSzego_eq_deformedPhi20_and_phi20 {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜} (hq : q ≠ 0)
    (hx : x ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) (y : 𝕜) :
    QCalculus.rogersSzego n q x y =
        x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q 1 (q ^ n * y / x) ∧
      QCalculus.rogersSzego n q x y =
        x ^ n * QCalculus.basicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ n * y / x) := by
  have h1 :
      QCalculus.rogersSzego n q x y =
        x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q 1 (q ^ n * y / x) := by
    rw [← deformedHomogPoly_one_mid, deformedHomogPoly_eq_deformedPhi20 hq hx n hqq y 1]
  refine ⟨h1, ?_⟩
  rwa [QCalculus.deformedBasicHypergeom_one_left] at h1

/-- Counterexample refuting the extra factor $q^{\binom{n}{2}}$ in the ${}_2\Phi_0$
representation of $\mathrm{h}_n(x \mid q^{-1})$: at $n = 2, x = 1, q = 1 / 2$,
$\mathrm{h}_2(1 \mid 2) = 5 \ne 5 / 2$. -/
theorem rogersSzegoUnivar_inv_hypergeom_cimart_false :
    rogersSzegoUnivar (1 : ℝ) (1 / 2)⁻¹ 2 ≠
      (1 / 2 : ℝ) ^ (Nat.choose 2 2) *
        QCalculus.deformedBasicHypergeom ![((1 / 2 : ℝ)⁻¹) ^ 2, 0] ![] (1 / 2) ((1 / 2) ^ 2)
          (1 / 2 * 1) := by
  rw [rogersSzegoUnivar_def, deformedBasicHypergeom_phi20_eq_sum_range (by norm_num),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [QAnalogue.qBinom_succ_succ, TauCeti.qPochhammer_succ]
  norm_num

/-- Repaired ${}_2\Phi_0$ and ${}_1\phi_1$ representations of the inverse-base univariate
Rogers--Szegő polynomial $\mathrm{h}_n(x \mid q^{-1})$:
$\mathrm{h}_n(x \mid q^{-1}) = {}_2\Phi_0(q^{-n}, 0; -; q, q^2, q x) =
{}_1\phi_1(q^{-n}; 0; q, q x)$. -/
theorem rogersSzegoUnivar_inv_eq_phi11 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : q ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    rogersSzegoUnivar x q⁻¹ n =
        QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ 2) (q * x) ∧
      rogersSzegoUnivar x q⁻¹ n = QCalculus.phi11 (q⁻¹ ^ n) 0 q (q * x) := by
  have hterm :
      rogersSzegoUnivar x q⁻¹ n =
        ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (q ^ (k * (n - k)))⁻¹ * x ^ k := by
    rw [rogersSzegoUnivar_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [qBinom_inv hq hkn]
    ring
  have h1 :
      rogersSzegoUnivar x q⁻¹ n =
        QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ 2) (q * x) := by
    rw [hterm, deformedBasicHypergeom_phi20_eq_sum_range hq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hqk := qPochhammer_ne_zero_of_le hqq hkn
    have hqnk := qPochhammer_ne_zero_of_le hqq (Nat.sub_le n k)
    rw [QCalculus.qPochhammer_inv_pow_eq hq hkn hqnk,
      QCalculus.qBinom_eq_qPochhammer_div hkn hqk hqnk]
    have hneg : (-1 : 𝕜) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hqch : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq
    have hqnk_pow : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
    have hqknk_pow : q ^ (k * (n - k)) ≠ 0 := pow_ne_zero _ hq
    have hexp : 2 * k.choose 2 + k + k * (n - k) = n * k := by
      rw [two_mul_choose_two_add']
      zify [hkn]
      ring
    rw [← pow_mul q 2, mul_pow]
    field_simp [hqk, hqnk, hneg, hqch, hqnk_pow, hqknk_pow]
    rw [← hexp, pow_add, pow_add]
    ring
  exact ⟨h1, h1.trans (deformedPhi20_sq_eq_phi11 hq n (q * x))⟩

/-- Specialization 3: ${}_2\Phi_0$ and ${}_2\phi_1$ representations of the finite $q$-Pochhammer
symbol $(x; q)_n = {}_2\Phi_0(q^{-n}, 0; -; q, q, -q^n x) = {}_2\phi_1(q^{-n}, 0; 0; q, q^n x)$. -/
theorem qPochhammer_eq_deformedPhi20_and_phi21 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : q ≠ 0)
    (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    TauCeti.qPochhammer x q n =
        QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q q (-(q ^ n * x)) ∧
      TauCeti.qPochhammer x q n = QCalculus.phi21 (q⁻¹ ^ n) 0 0 q (q ^ n * x) := by
  have h1 :
      TauCeti.qPochhammer x q n =
        QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q q (-(q ^ n * x)) := by
    rw [← deformedHomogPoly₂_one_neg_self, deformedHomogPoly₂_one_left,
      deformedHomogPoly_eq_deformedPhi20 hq one_ne_zero n hqq (-x) q]
    simp [mul_neg]
  have h2 :
      QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q q (-(q ^ n * x)) =
        QCalculus.phi21 (q⁻¹ ^ n) 0 0 q (q ^ n * x) := by
    rw [QCalculus.phi21_def, QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
    refine tsum_congr fun k ↦ ?_
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      QCalculus.basicHypergeomTerm_def]
    simp only [Fin.prod_univ_two, Fin.prod_univ_zero, Fin.prod_univ_one]
    have he1 : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = (-1 : ℤ) := rfl
    have he2 : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
      mul_one, he1, he2, zpow_neg_one, zpow_zero]
    rw [neg_pow (q ^ n * x) k]
    have hneg : (-1 : 𝕜) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hch : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq
    have hcoeff :
        q ^ (k.choose 2) * ((-1 : 𝕜) ^ k * q ^ (k.choose 2))⁻¹ * (-1 : 𝕜) ^ k = 1 := by
      rw [mul_inv]
      calc
        q ^ k.choose 2 * (((-1 : 𝕜) ^ k)⁻¹ * (q ^ k.choose 2)⁻¹) * (-1 : 𝕜) ^ k
            = (q ^ k.choose 2 * (q ^ k.choose 2)⁻¹) *
                (((-1 : 𝕜) ^ k)⁻¹ * (-1 : 𝕜) ^ k) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hch, inv_mul_cancel₀ hneg, mul_one]
    calc
      q ^ k.choose 2 *
          (TauCeti.qPochhammer (q⁻¹ ^ n) q k / TauCeti.qPochhammer q q k *
            ((-1 : 𝕜) ^ k * q ^ k.choose 2)⁻¹ * ((-1 : 𝕜) ^ k * (q ^ n * x) ^ k))
          = (q ^ k.choose 2 * ((-1 : 𝕜) ^ k * q ^ k.choose 2)⁻¹ * (-1 : 𝕜) ^ k) *
              (TauCeti.qPochhammer (q⁻¹ ^ n) q k / TauCeti.qPochhammer q q k *
                (q ^ n * x) ^ k) := by ring
      _ = TauCeti.qPochhammer (q⁻¹ ^ n) q k / TauCeti.qPochhammer q q k *
            (q ^ n * x) ^ k := by rw [hcoeff, one_mul]
  exact ⟨h1, h1.trans h2⟩

/-- Counterexample refuting the negative sign $-q^{n + 1} y / x$ in the ${}_1\phi_1$
representation of $\mathrm{S}_n(x, y; q)$: at $n = 1, x = 1, y = 1, q = 1 / 2$,
$\mathrm{S}_1(1, 1; 1 / 2) = 3 / 2 \ne 1 / 2$. -/
theorem homogStieltjesWigert_phi11_cimart_false :
    homogStieltjesWigert (1 : ℝ) 1 (1 / 2) 1 ≠
      (1 : ℝ) ^ 1 * QCalculus.phi11 ((1 / 2 : ℝ)⁻¹ ^ 1) 0 (1 / 2) (-((1 / 2) ^ (1 + 1) * 1 / 1)) :=
  by
  rw [homogStieltjesWigert_def, inv_pow, QCalculus.phi11_inv_pow_eq_sum_range (by norm_num),
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp [TauCeti.qPochhammer_succ]
  norm_num

/-- Repaired ${}_2\Phi_0$ and ${}_1\phi_1$ representations of the homogeneous Stieltjes--Wigert
polynomial $\mathrm{S}_n(x, y; q) = x^n {}_2\Phi_0(q^{-n}, 0; -; q, q^2, q^{n + 1} y / x) =
x^n {}_1\phi_1(q^{-n}; 0; q, q^{n + 1} y / x)$. -/
theorem homogStieltjesWigert_eq_deformedPhi20_and_phi11 {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜}
    (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) (y : 𝕜) :
    homogStieltjesWigert x y q n =
        x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ 2)
          (q ^ (n + 1) * y / x) ∧
      homogStieltjesWigert x y q n =
        x ^ n * QCalculus.phi11 (q⁻¹ ^ n) 0 q (q ^ (n + 1) * y / x) := by
  have h1 :
      homogStieltjesWigert x y q n =
        x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ 2)
          (q ^ (n + 1) * y / x) := by
    rw [homogStieltjesWigert_eq_deformedHomogPoly,
      deformedHomogPoly_eq_deformedPhi20 hq hx n hqq (q * y) (q ^ 2), pow_succ']
    ring_nf
  exact ⟨h1, h1.trans (by rw [deformedPhi20_sq_eq_phi11 hq n])⟩

/-- Counterexample refuting the ${}_4\phi_2$ representation of $\mathrm{E}_n(x, y; q)$: at
$n = 1, x = 1, y = 1, q = 1 / 4$, the published ${}_4\phi_2$ evaluates to
$5 / 2 \ne 2 = \mathrm{E}_1(1, 1; 1 / 4)$. -/
theorem extonPoly_phi42_cimart_false :
    extonPoly (1 : ℂ) 1 (1 / 4) 1 ≠
      (1 : ℂ) ^ 1 *
        QCalculus.basicHypergeom
          ![(1 / 4 : ℂ) ^ (-(1 : ℂ) / 2), -((1 / 4 : ℂ) ^ (-(1 : ℂ) / 2)), 1 / 4, 0]
          ![(1 / 4 : ℂ) ^ (1 / 2 : ℂ), -((1 / 4 : ℂ) ^ (1 / 2 : ℂ))]
          ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ((1 / 4 : ℂ) ^ 1 * 1 / 1) := by
  have hhalf : (1 / 4 : ℂ) ^ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hr : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hr]
  have hnhalf : (1 / 4 : ℂ) ^ (-(1 : ℂ) / 2) = 2 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (-(1 : ℂ) / 2) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hr : (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← Real.rpow_intCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hr]
    norm_num
  have hL : extonPoly (1 : ℂ) 1 (1 / 4) 1 = 2 := by
    rw [extonPoly_eq_deformedHomogPoly, deformedHomogPoly_one]
    norm_num
  have hsum :
      QCalculus.basicHypergeom ![2, -2, (1 / 4 : ℂ), 0] ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
          (1 / 2 : ℂ) (1 / 4) =
        ∑ k ∈ Finset.range (1 + 1),
          QCalculus.basicHypergeomTerm ![2, -2, (1 / 4 : ℂ), 0] ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
            (1 / 2 : ℂ) (1 / 4) k :=
    QCalculus.basicHypergeom_eq_sum_range_of_inv_pow ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (1 / 4) 1 0 (by norm_num)
  rw [show ((1 / 4 : ℂ) ^ 1 * 1 / 1) = (1 / 4 : ℂ) by norm_num, hL, hhalf, hnhalf, one_pow,
    one_mul, hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_four, Fin.prod_univ_two,
    TauCeti.qPochhammer_one]
  norm_num

/-- General square-root ${}_2\Phi_0$ and ${}_3\phi_1$ representation for `deformedHomogPoly` when
`sqq ^ 2 = q`, $q \ne 0$, $x \ne 0$, and $(q; q)_n \ne 0$. -/
theorem deformedHomogPoly_sq_eq_deformedPhi20_and_phi31 {𝕜 : Type*} [NormedField 𝕜] {q sqq x : 𝕜}
    (hsq : sqq ^ 2 = q) (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (y : 𝕜) :
    deformedHomogPoly x y sqq q n =
        x ^ n * QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q sqq (q ^ n * y / x) ∧
      deformedHomogPoly x y sqq q n =
        x ^ n *
          QCalculus.basicHypergeom ![sqq⁻¹ ^ n, -(sqq⁻¹ ^ n), 0] ![-sqq] sqq (q ^ n * y / x) := by
  have h1 := deformedHomogPoly_eq_deformedPhi20 hq hx n hqq y sqq
  have hsq_ne : sqq ≠ 0 := fun h ↦ hq (by rw [← hsq, h, zero_pow two_ne_zero])
  have h2 :
      QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q sqq (q ^ n * y / x) =
        QCalculus.basicHypergeom ![sqq⁻¹ ^ n, -(sqq⁻¹ ^ n), 0] ![-sqq] sqq (q ^ n * y / x) := by
    rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
    refine tsum_congr fun k ↦ ?_
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_zero, Fin.prod_univ_three,
      Fin.prod_univ_one]
    have he1 : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = (-1 : ℤ) := rfl
    have he2 : ((1 : ℤ) + (1 : ℕ) - (3 : ℕ)) = (-1 : ℤ) := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_zero_left, mul_one, he1, he2,
      zpow_neg_one]
    have hnum :
        TauCeti.qPochhammer (sqq⁻¹ ^ n) sqq k * TauCeti.qPochhammer (-(sqq⁻¹ ^ n)) sqq k =
          TauCeti.qPochhammer (q⁻¹ ^ n) q k := by
      have hsq_inv : (sqq⁻¹ ^ n) ^ 2 = q⁻¹ ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, hsq]
      rw [← QCalculus.qPochhammer_sq_sq, hsq, hsq_inv]
    have hden :
        TauCeti.qPochhammer sqq sqq k * TauCeti.qPochhammer (-sqq) sqq k =
          TauCeti.qPochhammer q q k := by
      rw [← QCalculus.qPochhammer_sq_sq, hsq]
    rw [hnum, hden, ← hsq]
    have hneg : (-1 : 𝕜) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hch : sqq ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hsq_ne
    rw [← pow_mul sqq 2, two_mul, pow_add]
    field_simp [hneg, hch]
  refine ⟨h1, ?_⟩
  rw [h1, h2]

/-- Repaired ${}_2\Phi_0$ and ${}_3\phi_1$ representations of the Exton polynomial
$\mathrm{E}_n(x, y; q)$ when $q \ne 0$, $x \ne 0$, and $(q; q)_n \ne 0$. -/
theorem extonPoly_eq_deformedPhi20_and_phi31 {q x : ℂ} (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (y : ℂ) :
    extonPoly x y q n =
        x ^ n *
          QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ (1 / 2 : ℂ))
            (q ^ n * y / x) ∧
      extonPoly x y q n =
        x ^ n *
          QCalculus.basicHypergeom
            ![(q ^ (1 / 2 : ℂ))⁻¹ ^ n, -((q ^ (1 / 2 : ℂ))⁻¹ ^ n), 0]
            ![-(q ^ (1 / 2 : ℂ))] (q ^ (1 / 2 : ℂ)) (q ^ n * y / x) := by
  rw [extonPoly_eq_deformedHomogPoly]
  exact deformedHomogPoly_sq_eq_deformedPhi20_and_phi31 (cpow_half_sq q) hq hx n hqq y

/-- Repaired ${}_2\Phi_0$ and ${}_3\phi_1$ representations of the Exton polynomial
$\mathrm{E}_n(x, y; q)$ when $q \ne 0$, $\lVert q \rVert < 1$, and $x \ne 0$. -/
theorem extonPoly_eq_deformedPhi20_and_phi31_of_norm_lt_one {q x : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hx : x ≠ 0) (n : ℕ) (y : ℂ) :
    extonPoly x y q n =
        x ^ n *
          QCalculus.deformedBasicHypergeom ![q⁻¹ ^ n, 0] ![] q (q ^ (1 / 2 : ℂ))
            (q ^ n * y / x) ∧
      extonPoly x y q n =
        x ^ n *
          QCalculus.basicHypergeom
            ![(q ^ (1 / 2 : ℂ))⁻¹ ^ n, -((q ^ (1 / 2 : ℂ))⁻¹ ^ n), 0]
            ![-(q ^ (1 / 2 : ℂ))] (q ^ (1 / 2 : ℂ)) (q ^ n * y / x) :=
  extonPoly_eq_deformedPhi20_and_phi31 hq0 hx n (qPochhammer_self_ne_zero_of_norm_lt_one' hq1 n) y

end HypergeometricRepresentations

section QDifferenceEquation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Chen--Liu $q$-derivative lowering identity for `t ↦ deformedHomogPoly 1 t u q (n + 1)`:
$D_q \mathrm{R}_{n + 1}(1, x; u \mid q) = (1 - q^{n + 1}) \mathrm{R}_n(1, u x; u \mid q)$. -/
theorem chenLiuDeriv_deformedHomogPoly_one_left (q u x : 𝕜) (n : ℕ) :
    QCalculus.chenLiuDeriv q (fun t ↦ deformedHomogPoly 1 t u q (n + 1)) x =
      (1 - q ^ (n + 1)) * deformedHomogPoly 1 (u * x) u q n := by
  let p : Polynomial 𝕜 :=
    ∑ k ∈ Finset.range (n + 2),
      Polynomial.C (QAnalogue.qBinom q (n + 1) k * u ^ (k.choose 2)) * Polynomial.X ^ k
  have hp : (fun t : 𝕜 ↦ deformedHomogPoly 1 t u q (n + 1)) = fun t ↦ p.eval t := by
    ext t
    rw [deformedHomogPoly_def]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  rw [hp, QCalculus.chenLiuDeriv_eval_poly]
  have hderiv :
      QCalculus.chenLiuPolyDeriv q p =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((1 - q ^ (n + 1)) * (QAnalogue.qBinom q n k * u ^ ((k + 1).choose 2))) *
            Polynomial.X ^ k := by
    simp only [p, map_sum, ← Polynomial.smul_eq_C_mul, map_smul, QCalculus.chenLiuPolyDeriv_X_pow]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, sub_self, zero_smul, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    simp only [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hqb :
        QAnalogue.qBinom q (n + 1) (k + 1) * (1 - q ^ (k + 1)) =
          (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
      rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
      linear_combination (1 - q) * QAnalogue.qBinom_succ_mul_qInt q n k
    calc
      QAnalogue.qBinom q (n + 1) (k + 1) * u ^ ((k + 1).choose 2) * (1 - q ^ (k + 1))
          = (QAnalogue.qBinom q (n + 1) (k + 1) * (1 - q ^ (k + 1))) * u ^ ((k + 1).choose 2) := by
            ring
      _ = (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k * u ^ ((k + 1).choose 2) := by
            rw [hqb, mul_assoc]
  rw [hderiv, Polynomial.eval_finsetSum, deformedHomogPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    choose_two_succ, pow_add, mul_pow, one_pow, mul_one]
  ring

/-- Proportional functional $q$-difference equation satisfied by
$y(x) = \mathrm{R}_n(1, x; u \mid q)$ with initial condition $y(0) = 1$:
$(D_q y)(u^{-1} x) + q^{n - 1} x (D_q y)(q^{-1} x) = (1 - q^n) y(x)$. -/
theorem deformedHomogPoly_qDiffEq {u q : 𝕜} (hu : u ≠ 0) (hq : q ≠ 0) (x : 𝕜) (n : ℕ) :
    QCalculus.chenLiuDeriv q (fun t ↦ deformedHomogPoly 1 t u q n) (u⁻¹ * x) +
        q ^ (n - 1) * x *
          QCalculus.chenLiuDeriv q (fun t ↦ deformedHomogPoly 1 t u q n) (q⁻¹ * x) =
      (1 - q ^ n) * deformedHomogPoly 1 x u q n ∧
      deformedHomogPoly 1 0 u q n = 1 := by
  refine ⟨?_, by simp⟩
  cases n with
  | zero =>
    simp [deformedHomogPoly_zero]
  | succ m =>
    rw [chenLiuDeriv_deformedHomogPoly_one_left, chenLiuDeriv_deformedHomogPoly_one_left,
      Nat.add_sub_cancel, show u * (u⁻¹ * x) = x by field_simp [hu]]
    have hsplit :
        deformedHomogPoly 1 x u q m + q ^ m * x * deformedHomogPoly 1 (u * (q⁻¹ * x)) u q m =
          deformedHomogPoly 1 x u q (m + 1) := by
      rw [deformedHomogPoly_def, deformedHomogPoly_def, deformedHomogPoly_def, Finset.mul_sum,
        Finset.sum_range_succ' _ (m + 1)]
      simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, one_pow, mul_one]
      have hpad :
          (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) * u ^ ((k + 1).choose 2) * x ^ (k + 1)) + 1 =
            ∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom q m k * u ^ (k.choose 2) * x ^ k := by
        rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
          zero_mul, zero_mul, add_zero, Finset.sum_range_succ' _ m]
        simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, mul_one]
      have hshift :
          (∑ k ∈ Finset.range (m + 1),
              q ^ m * x * (QAnalogue.qBinom q m k * u ^ (k.choose 2) * (u * (q⁻¹ * x)) ^ k)) =
            ∑ k ∈ Finset.range (m + 1),
              q ^ (m - k) * QAnalogue.qBinom q m k * u ^ ((k + 1).choose 2) * x ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hqm : q ^ m * (q⁻¹) ^ k = q ^ (m - k) := by
          have hadd : k + (m - k) = m := Nat.add_sub_cancel' hkm
          calc
            q ^ m * (q⁻¹) ^ k = q ^ (k + (m - k)) * (q⁻¹) ^ k := by rw [hadd]
            _ = q ^ (m - k) * (q ^ k * (q⁻¹) ^ k) := by rw [pow_add]; ring
            _ = q ^ (m - k) := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero k hq), mul_one]
        rw [choose_two_succ, pow_add, mul_pow, mul_pow, pow_succ' x k]
        calc
          q ^ m * x * (QAnalogue.qBinom q m k * u ^ (k.choose 2) * (u ^ k * ((q⁻¹) ^ k * x ^ k)))
              = (q ^ m * (q⁻¹) ^ k) * QAnalogue.qBinom q m k * (u ^ (k.choose 2) * u ^ k) *
                  (x ^ k * x) := by ring
          _ = _ := by rw [hqm]; ring
      rw [hshift, ← hpad, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [QAnalogue.qBinom_succ_succ']
      ring
    calc
      (1 - q ^ (m + 1)) * deformedHomogPoly 1 x u q m +
          q ^ m * x * ((1 - q ^ (m + 1)) * deformedHomogPoly 1 (u * (q⁻¹ * x)) u q m)
          = (1 - q ^ (m + 1)) *
              (deformedHomogPoly 1 x u q m +
                q ^ m * x * deformedHomogPoly 1 (u * (q⁻¹ * x)) u q m) := by ring
      _ = (1 - q ^ (m + 1)) * deformedHomogPoly 1 x u q (m + 1) := by rw [hsplit]

/-- Integer-exponent version of `deformedHomogPoly_qDiffEq` using `q ^ ((n : ℤ) - 1)`, matching
$q^{n - 1} = q^{-1}$ at $n = 0$. -/
theorem deformedHomogPoly_qDiffEq_zpow {u q : 𝕜} (hu : u ≠ 0) (hq : q ≠ 0) (x : 𝕜) (n : ℕ) :
    QCalculus.chenLiuDeriv q (fun t ↦ deformedHomogPoly 1 t u q n) (u⁻¹ * x) +
        q ^ ((n : ℤ) - 1) * x *
          QCalculus.chenLiuDeriv q (fun t ↦ deformedHomogPoly 1 t u q n) (q⁻¹ * x) =
      (1 - q ^ n) * deformedHomogPoly 1 x u q n ∧
      deformedHomogPoly 1 0 u q n = 1 := by
  cases n with
  | zero =>
    simp [deformedHomogPoly_zero]
  | succ m =>
    simpa [Nat.cast_succ] using deformedHomogPoly_qDiffEq hu hq x (m + 1)

/-- Equivalence between the $q$-difference equation (`1 ≤ n`, guarding `ℕ` subtraction `n - 1`)
and its expanded form for any `f : 𝕜 → 𝕜` when $u \ne 0$, $q \ne 0$, and $x \ne 0$:
$(D_q f)(u^{-1} x) + q^{n - 1} x (D_q f)(q^{-1} x) = (1 - q^n) f(x) \iff
f(u^{-1} x) - f(q u^{-1} x) + q^n u^{-1} x f(q^{-1} x) - u^{-1} x f(x) = 0$. -/
theorem deformedHomogPoly_qDiffEq_iff (f : 𝕜 → 𝕜) {u q x : 𝕜} (hu : u ≠ 0) (hq : q ≠ 0)
    (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    QCalculus.chenLiuDeriv q f (u⁻¹ * x) +
        q ^ (n - 1) * x * QCalculus.chenLiuDeriv q f (q⁻¹ * x) = (1 - q ^ n) * f x ↔
      f (u⁻¹ * x) - f (q * u⁻¹ * x) + q ^ n * u⁻¹ * x * f (q⁻¹ * x) - u⁻¹ * x * f x = 0 := by
  have hux : u⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hu) hx
  have hqx : q⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hq) hx
  rw [QCalculus.chenLiuDeriv_of_ne_zero hux, QCalculus.chenLiuDeriv_of_ne_zero hqx,
    show q * (u⁻¹ * x) = q * u⁻¹ * x by ring, show q * (q⁻¹ * x) = x by field_simp [hq]]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, Nat.add_sub_cancel]
  have hmul :
      q ^ m * x * ((f (q⁻¹ * x) - f x) / (q⁻¹ * x)) = q ^ (m + 1) * (f (q⁻¹ * x) - f x) := by
    rw [pow_succ']
    field_simp [hq, hx]
  rw [hmul]
  constructor
  · intro h
    have h1 := congrArg (· * (u⁻¹ * x)) h
    rw [add_mul, div_mul_cancel₀ _ hux] at h1
    linear_combination h1
  · intro h
    apply mul_right_cancel₀ hux
    rw [add_mul, div_mul_cancel₀ _ hux]
    linear_combination h

/-- Unconditional integer-exponent equivalence (including $n = 0$) between the $q$-difference
equation with $q^{(n : \mathbb{Z}) - 1}$ and its expanded form for any `f : 𝕜 → 𝕜` when
$u \ne 0$, $q \ne 0$, and $x \ne 0$. -/
theorem deformedHomogPoly_qDiffEq_zpow_iff (f : 𝕜 → 𝕜) {u q x : 𝕜} (hu : u ≠ 0) (hq : q ≠ 0)
    (hx : x ≠ 0) (n : ℕ) :
    QCalculus.chenLiuDeriv q f (u⁻¹ * x) +
        q ^ ((n : ℤ) - 1) * x * QCalculus.chenLiuDeriv q f (q⁻¹ * x) = (1 - q ^ n) * f x ↔
      f (u⁻¹ * x) - f (q * u⁻¹ * x) + q ^ n * u⁻¹ * x * f (q⁻¹ * x) - u⁻¹ * x * f x = 0 := by
  have hux : u⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hu) hx
  have hqx : q⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hq) hx
  rw [QCalculus.chenLiuDeriv_of_ne_zero hux, QCalculus.chenLiuDeriv_of_ne_zero hqx,
    show q * (u⁻¹ * x) = q * u⁻¹ * x by ring, show q * (q⁻¹ * x) = x by field_simp [hq]]
  have hmul :
      q ^ ((n : ℤ) - 1) * x * ((f (q⁻¹ * x) - f x) / (q⁻¹ * x)) =
        q ^ n * (f (q⁻¹ * x) - f x) := by
    rw [zpow_sub₀ hq, zpow_natCast, zpow_one]
    field_simp [hq, hx]
  rw [hmul]
  constructor
  · intro h
    have h1 := congrArg (· * (u⁻¹ * x)) h
    rw [add_mul, div_mul_cancel₀ _ hux] at h1
    linear_combination h1
  · intro h
    apply mul_right_cancel₀ hux
    rw [add_mul, div_mul_cancel₀ _ hux]
    linear_combination h

end QDifferenceEquation

end Papers.arxiv_2409_06878
