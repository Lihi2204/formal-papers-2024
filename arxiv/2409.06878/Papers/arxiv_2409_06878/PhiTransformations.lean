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

public import Papers.arxiv_2409_06878.QExpOperator
public import Papers.arxiv_2409_06878.MehlerAndSrivastava

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 6.5: Transformation Formulas for ${}_2\Phi_1$

Formalization of Section 6.5 (`cimart.tex:1563-1717`) of Ronald
Orozco López (`arXiv:2409.06878`): `eqn_e-phi2`, repaired `eqn_e-phi`, Corollaries 1--7, and
disproofs/repairs for all five source discrepancies (`eqn_e-phi` `L1581`: missing numerator $(b
x; q)_k$;
Cor. 1 `L1592`: LHS $a y$ vs $b y$; Cor. 2 `L1614`: numerator $0$ vs $b x$; Cor. 4 `L1650-1656`:
wrong signs and numerator $0$ vs $b x$; Cor. 5 `L1674, L1676`: $q^{2 k} a y$ vs $q^{2 k + 1} a y$
and missing numerator $(b x; q)_k$).
-/

public section

namespace Papers.arxiv_2409_06878

private lemma two_mul_choose_two_add'' (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  cases k with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma three_mul_choose_two_add' (k : ℕ) : 3 * k.choose 2 + k = (3 * k ^ 2 - k) / 2 := by
  have := two_mul_choose_two_add'' k; omega

private lemma neg_one_pow_sq_mul' {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_three' {R : Type*} [Ring R] (n : ℕ) :
    ((-1 : R) ^ n) ^ 3 = (-1 : R) ^ n := by
  rw [pow_succ, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma cpow_half_sq'' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma mul_pow_ne_one {𝕜 : Type*} [NormedField 𝕜] {c q : 𝕜} (hc : ‖c‖ < 1) (hq : ‖q‖ < 1)
    (j : ℕ) : c * q ^ j ≠ 1 := fun h ↦
  ((mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hc).ne
    (by simpa [norm_mul, norm_pow] using congrArg norm h)

private lemma qPochhammerInf_split {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q c : 𝕜}
    (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ k) q = TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q k :=
  eq_div_of_mul_eq (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j)
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k])

private lemma norm_inv_qPochhammer_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q c : 𝕜}
    (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) : ‖(TauCeti.qPochhammer c q k)⁻¹‖ ≤
      (1 + ‖c‖) * Real.exp (‖c‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf c q‖ := by
  rw [show (TauCeti.qPochhammer c q k)⁻¹ = TauCeti.qPochhammerInf (c * q ^ k) q /
      TauCeti.qPochhammerInf c q by rw [qPochhammerInf_split hq hc k]; field_simp
      [TauCeti.qPochhammerInf_ne_zero hq hc, TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j],
    norm_div]
  refine div_le_div_of_nonneg_right ((TauCeti.norm_qPochhammerInf_le hq _).trans ?_) (norm_nonneg _)
  have hck : ‖c * q ^ k‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hq.le)
  exact mul_le_mul ((norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
      hq.le).trans hck) (sub_pos.mpr hq).le)) (Real.exp_nonneg _) (by positivity)

private lemma summable_uncurry_qExp_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u₁ u₂ z₁ z₂ : 𝕜} (hq : ‖q‖ < 1) (hu₁ : ‖u₁‖ < 1 ∨ (‖u₁‖ ≤ 1 ∧ ‖z₁‖ < 1))
    (hu₂ : ‖u₂‖ < 1 ∨ (‖u₂‖ ≤ 1 ∧ ‖z₂‖ < 1)) {F : ℕ → ℕ → 𝕜} {C : ℝ}
    (hF : ∀ k n, ‖F k n‖ ≤ C * ‖QCalculus.deformedQExpTerm q u₁ z₁ k‖ *
      ‖QCalculus.deformedQExpTerm q u₂ z₂ n‖) : Summable (Function.uncurry F) :=
  Summable.of_norm_bounded (((QCalculus.summable_norm_deformedQExpTerm hq hu₁).mul_of_nonneg
    (QCalculus.summable_norm_deformedQExpTerm hq hu₂) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)).mul_left C) fun ⟨k, n⟩ ↦ (hF k n).trans_eq (by ring)

private lemma diag_qExpTerm_product {𝕜 : Type*} [NormedField 𝕜] {a b q u y : 𝕜} (hb0 : b ≠ 0)
    (hq : ‖q‖ < 1) {k m : ℕ} (hkm : k ≤ m) :
    u ^ (k * (m - k)) * QCalculus.deformedQExpTerm q (u * q) (-a * y) k *
        QCalculus.deformedQExpTerm q u (b * y) (m - k) = u ^ m.choose 2 *
      ((b * y) ^ m / TauCeti.qPochhammer q q m) *
      ((-1 : 𝕜) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q m k * (a / b) ^ k) := by
  have hqb : (TauCeti.qPochhammer q q k)⁻¹ * (TauCeti.qPochhammer q q (m - k))⁻¹ =
      QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m := by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkm, div_div,
      mul_comm (TauCeti.qPochhammer q q k * _), ← div_div,
      div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m), one_div, mul_inv]
  have hpow : u ^ (k * (m - k)) * (u * q) ^ k.choose 2 * u ^ (m - k).choose 2 =
      u ^ m.choose 2 * q ^ k.choose 2 := by
    have hch := choose_two_add k (m - k); rw [Nat.add_sub_cancel' hkm] at hch
    rw [mul_pow u q, hch, pow_add u, pow_add u]; ring
  have hneg : (-a * y) ^ k * (b * y) ^ (m - k) = (b * y) ^ m * ((-1 : 𝕜) ^ k * (a / b) ^ k) := by
    have hadd (w : 𝕜) : w ^ k * w ^ (m - k) = w ^ m := by rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [neg_mul, neg_pow, mul_pow, mul_pow, mul_pow, div_pow, ← hadd b, ← hadd y]; field_simp [hb0]
  rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def]
  calc u ^ (k * (m - k)) * ((u * q) ^ k.choose 2 * ((-a * y) ^ k / TauCeti.qPochhammer q q k)) *
        (u ^ (m - k).choose 2 * ((b * y) ^ (m - k) / TauCeti.qPochhammer q q (m - k)))
    _ = (u ^ (k * (m - k)) * (u * q) ^ k.choose 2 * u ^ (m - k).choose 2) *
          ((TauCeti.qPochhammer q q k)⁻¹ * (TauCeti.qPochhammer q q (m - k))⁻¹) *
          ((-a * y) ^ k * (b * y) ^ (m - k)) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [hqb, hpow, hneg]; simp only [div_eq_mul_inv]; ring

private lemma phi21_zero_term {𝕜 : Type*} [NormedField 𝕜] (a c q u z : 𝕜) (k : ℕ) :
    QCalculus.deformedBasicHypergeomTerm ![a, 0] ![c] q u z k = u ^ k.choose 2 *
      (TauCeti.qPochhammer a q k / (TauCeti.qPochhammer c q k * TauCeti.qPochhammer q q k)) *
      z ^ k := by
  simp only [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    TauCeti.qPochhammer_zero_left, mul_one, show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl,
    zpow_zero, div_eq_mul_inv]; ring

private lemma phi11_zero_term {𝕜 : Type*} [NormedField 𝕜] (c q u z : 𝕜) (n : ℕ) :
    QCalculus.deformedBasicHypergeomTerm ![0] ![c] q u z n = (u * q) ^ n.choose 2 *
      (TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n)⁻¹ * ((-1 : 𝕜) ^ n * z ^ n) := by
  simp only [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one, mul_pow u q,
    div_eq_mul_inv]; ring

private lemma deformedBasicHypergeom_snoc_zero {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (hrs : r ≤ s) (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom (Fin.snoc a 0) b q q z =
      QCalculus.basicHypergeom a b q (-z) := tsum_congr fun k ↦ by
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_castSucc, Fin.snoc_last,
    TauCeti.qPochhammer_zero_left, mul_one, Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.snoc_castSucc], show ((1 : ℤ) + (s : ℕ) - ((r + 1 : ℕ) : ℤ)) = ((s - r : ℕ) : ℤ)
      by omega, show ((1 : ℤ) + (s : ℕ) - (r : ℕ)) = ((s - r + 1 : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_natCast, pow_succ, neg_pow z k, div_eq_mul_inv]
  have h1 : (-1 : 𝕜) ^ k * q ^ k.choose 2 * ((-1 : 𝕜) ^ k * z ^ k) = q ^ k.choose 2 * z ^ k := by
    rw [mul_mul_mul_comm, neg_one_pow_sq_mul', one_mul]
  rw [← mul_assoc _ _ ((-1 : 𝕜) ^ k * q ^ k.choose 2),
    mul_assoc _ ((-1 : 𝕜) ^ k * q ^ k.choose 2), h1]; ring

private lemma deformedPhi11_zero_sq_eq_phi02 {𝕜 : Type*} [NormedField 𝕜] (c q z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q (q ^ 2) (q * z) =
      QCalculus.basicHypergeom ![] ![c, 0] q (q * z) := tsum_congr fun n ↦ by
  simp only [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_zero, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one, zpow_one, zpow_natCast,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, show ((1 : ℤ) + (2 : ℕ) - (0 : ℕ)) =
      ((3 : ℕ) : ℤ) from rfl, mul_pow ((-1 : 𝕜) ^ n), neg_one_pow_three',
    show (q ^ n.choose 2) ^ 3 = (q ^ 2) ^ n.choose 2 * q ^ n.choose 2 by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, ← pow_mul, mul_comm _ 2, pow_mul]]; ring

private lemma deformedPhi11_zero_sq_eq_phi13 {𝕜 : Type*} [NormedField 𝕜] {q sqq c sc : 𝕜}
    (hsq : sqq ^ 2 = q) (hsc : sc ^ 2 = c) (z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q sqq z =
      QCalculus.basicHypergeom ![0] ![sc, -sc, -sqq] sqq z := tsum_congr fun n ↦ by
  simp only [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, div_eq_mul_inv,
    show ((1 : ℤ) + (3 : ℕ) - (1 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_one, zpow_natCast]
  have hscq := QCalculus.qPochhammer_sq_sq sc sqq n; rw [hsc, hsq] at hscq
  have hsqq := QCalculus.qPochhammer_sq_sq sqq sqq n; rw [hsq] at hsqq
  rw [show TauCeti.qPochhammer sqq sqq n * (TauCeti.qPochhammer sc sqq n * TauCeti.qPochhammer
      (-sc) sqq n * TauCeti.qPochhammer (-sqq) sqq n) = (TauCeti.qPochhammer sc sqq n *
      TauCeti.qPochhammer (-sc) sqq n) * (TauCeti.qPochhammer sqq sqq n *
      TauCeti.qPochhammer (-sqq) sqq n) by ring, ← hscq, ← hsqq, mul_pow, neg_one_pow_three',
    show (sqq ^ n.choose 2) ^ 3 = sqq ^ n.choose 2 * q ^ n.choose 2 by
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, ← pow_mul, mul_comm _ 2, pow_mul, hsq]]
  ring

private lemma sum_qBinom_qPochhammer_div_eq {𝕜 : Type*} [NormedField 𝕜] (a : 𝕜) {b q : 𝕜}
    (x : 𝕜) (hb0 : b ≠ 0) (hq : ‖q‖ < 1) (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : 𝕜) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q m k *
        (TauCeti.qPochhammer (b * x) q k / TauCeti.qPochhammer (a * x) q k) * (a / b) ^ k) =
      TauCeti.qPochhammer (a / b) q m / TauCeti.qPochhammer (a * x) q m := by
  by_cases hq0 : q = 0
  · subst hq0; cases m with
    | zero => simp
    | succ m =>
      have h1ax : 1 - a * x ≠ 0 := sub_ne_zero.mpr (by simpa using (hax 0).symm)
      rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m, Finset.sum_eq_zero
        (fun k _ ↦ by rw [zero_pow (Nat.choose_pos (by omega)).ne', mul_zero]; ring), zero_add]
      simp only [TauCeti.qPochhammer_succ_left, mul_zero, TauCeti.qPochhammer_zero_left, mul_one,
        pow_zero, pow_one, QAnalogue.qBinom_succ_succ, zero_mul, zero_add, show (0 : ℕ).choose 2 =
        0 from rfl, show (1 : ℕ).choose 2 = 0 from rfl, QAnalogue.qBinom_zero_right,
        TauCeti.qPochhammer_zero, div_one]
      rw [show (-1 : 𝕜) * ((1 - b * x) / (1 - a * x)) * (a / b) + 1 = 1 - (1 - b * x) * (a / b) /
        (1 - a * x) by ring, one_sub_div h1ax, sub_mul, one_mul, mul_div_assoc', show b * x * a =
        a * x * b by ring, mul_div_cancel_right₀ _ hb0]; congr 1; ring
  · by_cases hx0 : x = 0
    · subst hx0; simp only [mul_zero, TauCeti.qPochhammer_zero_left, div_one, mul_one]
      exact (QCalculus.qPochhammer_eq_sum_qBinom (a / b) q m).symm
    · have hqcv := QCalculus.sum_qChuVandermonde (q := q) (b := b * x) (c := a * x) hq0
        (mul_ne_zero hb0 hx0) (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m)
        (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hax j)
      rw [show a * x / (b * x) = a / b by field_simp [hb0, hx0]] at hqcv; rw [← hqcv]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m - k)
      rw [QCalculus.qPochhammer_inv_pow_eq hq0 hkm hmk,
        QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkm,
        show a * x * q ^ m / (b * x) = a / b * q ^ m by field_simp [hb0, hx0],
        mul_pow (a / b) (q ^ m) k, ← pow_mul q m k]
      field_simp [pow_ne_zero (m * k) hq0, hmk, QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one
        hq k, (TauCeti.qPochhammer_ne_zero_iff (a := a * x) (q := q) (m := k)).mpr fun j _ ↦ hax j]

private lemma half_pow_le_one (m : ℕ) : (1 / 2 : ℝ) ^ m ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma qPochhammer_half_pos (c : ℝ) (hc : c < 1) (k : ℕ) :
    0 < TauCeti.qPochhammer c (1 / 2) k := TauCeti.qPochhammer_pos hc (by norm_num) (by norm_num) k

private lemma qPochhammer_half_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∀ k : ℕ, TauCeti.qPochhammer c (1 / 2) k ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [TauCeti.qPochhammer_succ]
    exact (mul_le_of_le_one_right (qPochhammer_half_pos c hc1 k).le
      (sub_le_self _ (by positivity))).trans (qPochhammer_half_le_one hc0 hc1 k)

private lemma inv_qPochhammer_half_bound (c : ℝ) (hc : ‖c‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (TauCeti.qPochhammer c (1 / 2) k)⁻¹ ≤ C :=
  ⟨_, by positivity, fun k ↦ (le_abs_self _).trans
    (norm_inv_qPochhammer_le (by norm_num) (mul_pow_ne_one hc (by norm_num)) k)⟩

private lemma summable_half_mul (C : ℝ) : Summable fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C

private lemma tsum_half_series_mono {c : ℕ → ℝ} (hc0 : ∀ n, 0 < c n) (h0 : c 0 = 1)
    (hs : ∀ z : ℝ, ‖z‖ ≤ 1 → Summable fun n ↦ c n * z ^ n) {z₁ z₂ : ℝ}
    (hz1 : 0 ≤ z₁) (h12 : z₁ ≤ z₂) (hz2 : z₂ ≤ 1) :
    0 < (∑' n, c n * z₁ ^ n) ∧ (∑' n, c n * z₁ ^ n) ≤ ∑' n, c n * z₂ ^ n := by
  have hs1 := hs z₁ (by rw [Real.norm_of_nonneg hz1]; exact h12.trans hz2)
  have hs2 := hs z₂ (by rw [Real.norm_of_nonneg (hz1.trans h12)]; exact hz2)
  refine ⟨zero_lt_one.trans_le ((hs1.le_tsum 0 fun n _ ↦ by
    have := (hc0 n).le; positivity).trans_eq' (by simp [h0])),
    hs1.tsum_le_tsum (fun n ↦ by have := (hc0 n).le; gcongr) hs2⟩

private lemma tsum_ne_of_eq_of_lt {α β L R : ℕ → ℝ} (hα : ∀ k, α k = L k) (hβ : ∀ k, β k = R k)
    (hL0 : ∀ k, 0 ≤ L k) (hle : ∀ k, L k ≤ R k) {i : ℕ} (hlt : L i < R i) (hR : Summable R) :
    (∑' k, α k) ≠ ∑' k, β k := by
  rw [tsum_congr hα, tsum_congr hβ]
  exact ((Summable.of_nonneg_of_le hL0 hle hR).tsum_lt_tsum hle hlt hR).ne

/-- Master transformation formula (`cimart.tex:1568-1580`, `eqn_e-phi2`). -/
theorem deformedPhi21_transform_phi11 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q u x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1) (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1)
    (huby : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    QCalculus.deformedBasicHypergeom ![a / b, 0] ![a * x] q u (b * y) =
      ∑' k : ℕ, u ^ (k.choose 2) *
        ((b * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
        QCalculus.deformedBasicHypergeom ![0] ![a * x * q ^ k] q u (u ^ k * a * y) := by
  have hu : ‖u‖ ≤ 1 := huby.elim le_of_lt And.left
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  let F : ℕ → ℕ → 𝕜 := fun k n ↦ u ^ k.choose 2 * ((b * y) ^ k /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
      QCalculus.deformedBasicHypergeomTerm ![0] ![a * x * q ^ k] q u (u ^ k * a * y) n
  have hF : ∀ k n, F k n = u ^ (k * n) * (TauCeti.qPochhammer (a * x) q (k + n))⁻¹ *
      QCalculus.deformedQExpTerm q u (b * y) k *
      QCalculus.deformedQExpTerm q (u * q) (-a * y) n := fun k n ↦ by
    dsimp [F]; rw [phi11_zero_term, TauCeti.qPochhammer_add, QCalculus.deformedQExpTerm_def,
      QCalculus.deformedQExpTerm_def, show (-1 : 𝕜) ^ n * (u ^ k * a * y) ^ n =
        u ^ (k * n) * (-a * y) ^ n by rw [mul_pow, mul_pow, ← pow_mul, neg_mul]; ring]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hsumF : Summable (Function.uncurry F) :=
    summable_uncurry_qExp_prod hq huby (Or.inl huq) fun k n ↦ by
      rw [hF k n, norm_mul, norm_mul, norm_mul]
      have hu1 : ‖u ^ (k * n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu
      have h12 :=
        (mul_le_of_le_one_left (norm_nonneg _) hu1).trans (norm_inv_qPochhammer_le hq hax (k + n))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))
        (norm_nonneg _)
  have hdiag : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), F k (m - k)) =
      QCalculus.deformedBasicHypergeomTerm ![a / b, 0] ![a * x] q u (b * y) m := fun m ↦ by
    rw [← Finset.sum_range_reflect (fun k ↦ F k (m - k)) (m + 1)]
    calc (∑ n ∈ Finset.range (m + 1), F (m + 1 - 1 - n) (m - (m + 1 - 1 - n)))
      _ = ∑ n ∈ Finset.range (m + 1), u ^ m.choose 2 * ((b * y) ^ m /
            (TauCeti.qPochhammer (a * x) q m * TauCeti.qPochhammer q q m)) *
            ((-1 : 𝕜) ^ n * q ^ n.choose 2 * QAnalogue.qBinom q m n * (a / b) ^ n) :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            rw [show m + 1 - 1 - n = m - n by omega, Nat.sub_sub_self hnm, hF (m - n) n,
              show m - n + n = m by omega, mul_comm (m - n) n, show u ^ (n * (m - n)) *
                (TauCeti.qPochhammer (a * x) q m)⁻¹ * QCalculus.deformedQExpTerm q u (b * y)
                (m - n) * QCalculus.deformedQExpTerm q (u * q) (-a * y) n = (TauCeti.qPochhammer
                (a * x) q m)⁻¹ * (u ^ (n * (m - n)) * QCalculus.deformedQExpTerm q (u * q)
                (-a * y) n * QCalculus.deformedQExpTerm q u (b * y) (m - n)) by ring,
              diag_qExpTerm_product hb0 hq hnm]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [← Finset.mul_sum, ← QCalculus.qPochhammer_eq_sum_qBinom (a / b) q m,
        phi21_zero_term]; ring
  rw [QCalculus.deformedBasicHypergeom_def, ← tsum_congr hdiag, tsum_diag_eq_tsum_tsum hsumF]
  exact tsum_congr fun k ↦ by dsimp [F]; rw [tsum_mul_left, QCalculus.deformedBasicHypergeom_def]

/-- Disproof of literal `cimart.tex:1581` (`eqn_e-phi`, omitting $(b x; q)_k$) at $u = 0$. -/
theorem deformedPhi21_transform_deformedQExp_cimart_false :
    QCalculus.deformedBasicHypergeom ![(1 : ℝ) / 1, 0] ![(1 : ℝ) * (1 / 2)] (1 / 2) 0
        (1 * (1 / 2)) ≠
      ∑' k : ℕ, ((0 : ℝ) * (1 / 2)) ^ (k.choose 2) * ((-(1 : ℝ) * (1 / 2)) ^ k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer ((1 : ℝ) * (1 / 2))
            (1 / 2) k)) *
        QCalculus.deformedQExp (1 / 2) 0 ((0 : ℝ) ^ k * 1 * (1 / 2)) := by
  have hLHS : QCalculus.deformedBasicHypergeom ![(1 : ℝ) / 1, 0] ![(1 : ℝ) * (1 / 2)] (1 / 2) 0
      (1 * (1 / 2)) = 1 := by
    rw [QCalculus.deformedBasicHypergeom_def, tsum_eq_single 0 fun k hk ↦ by
      rw [phi21_zero_term]; rcases k with _ | _ | m
      · exact absurd rfl hk
      · simp
      · simp [zero_pow (Nat.choose_pos (by omega : 2 ≤ m + 2)).ne']]; simp
  have hRHS : (∑' k : ℕ, ((0 : ℝ) * (1 / 2)) ^ (k.choose 2) * ((-(1 : ℝ) * (1 / 2)) ^ k /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer ((1 : ℝ) * (1 / 2))
          (1 / 2) k)) * QCalculus.deformedQExp (1 / 2) 0 ((0 : ℝ) ^ k * 1 * (1 / 2))) = 0 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      simp [zero_pow (Nat.choose_pos (Finset.mem_range.not.mp hk |> Nat.not_lt.mp)).ne']]
    simp [Finset.sum_range_succ, TauCeti.qPochhammer_one]; norm_num
  rw [hLHS, hRHS]; norm_num

/-- Repaired transformation formula (`cimart.tex:1581`, `eqn_e-phi`) restoring $(b x; q)_k$. -/
theorem deformedPhi21_transform_deformedQExp {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q u x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1) (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1)
    (huby : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    QCalculus.deformedBasicHypergeom ![a / b, 0] ![a * x] q u (b * y) =
      ∑' k : ℕ, (u * q) ^ (k.choose 2) *
        (TauCeti.qPochhammer (b * x) q k * (-a * y) ^ k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
        QCalculus.deformedQExp q u (u ^ k * b * y) := by
  have hu : ‖u‖ ≤ 1 := huby.elim le_of_lt And.left
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  let G : ℕ → ℕ → 𝕜 := fun k n ↦ (u * q) ^ k.choose 2 * (TauCeti.qPochhammer (b * x) q k *
      (-a * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
      QCalculus.deformedQExpTerm q u (u ^ k * b * y) n
  have hG : ∀ k n, G k n = u ^ (k * n) *
      (TauCeti.qPochhammer (b * x) q k * (TauCeti.qPochhammer (a * x) q k)⁻¹) *
      QCalculus.deformedQExpTerm q (u * q) (-a * y) k *
      QCalculus.deformedQExpTerm q u (b * y) n := fun k n ↦ by
    dsimp [G]; rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def,
      QCalculus.deformedQExpTerm_def, show (u ^ k * b * y) ^ n = u ^ (k * n) * (b * y) ^ n by
        rw [mul_assoc, mul_pow, ← pow_mul]]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hsumG : Summable (Function.uncurry G) :=
    summable_uncurry_qExp_prod hq (Or.inl huq) huby fun k n ↦ by
      rw [hG k n, norm_mul, norm_mul, norm_mul, norm_mul]
      have hu1 : ‖u ^ (k * n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu
      have hpre := (mul_le_of_le_one_left (by positivity) hu1).trans (mul_le_mul
        (QCalculus.norm_qPochhammer_le_exp (b * x) hq k) (norm_inv_qPochhammer_le hq hax k)
        (norm_nonneg _) (Real.exp_nonneg _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpre (norm_nonneg _))
        (norm_nonneg _)
  have hdiag : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), G k (m - k)) =
      QCalculus.deformedBasicHypergeomTerm ![a / b, 0] ![a * x] q u (b * y) m := fun m ↦ by
    calc (∑ k ∈ Finset.range (m + 1), G k (m - k))
      _ = ∑ k ∈ Finset.range (m + 1), u ^ m.choose 2 * ((b * y) ^ m / TauCeti.qPochhammer q q m) *
            ((-1 : 𝕜) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q m k *
              (TauCeti.qPochhammer (b * x) q k / TauCeti.qPochhammer (a * x) q k) * (a / b) ^ k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hG k (m - k), show u ^ (k * (m - k)) * (TauCeti.qPochhammer (b * x) q k *
                (TauCeti.qPochhammer (a * x) q k)⁻¹) * QCalculus.deformedQExpTerm q (u * q)
                (-a * y) k * QCalculus.deformedQExpTerm q u (b * y) (m - k) =
                (TauCeti.qPochhammer (b * x) q k / TauCeti.qPochhammer (a * x) q k) *
                (u ^ (k * (m - k)) * QCalculus.deformedQExpTerm q (u * q) (-a * y) k *
                QCalculus.deformedQExpTerm q u (b * y) (m - k)) by simp only [div_eq_mul_inv]; ring,
              diag_qExpTerm_product hb0 hq hkm]; ring
      _ = _ := by rw [← Finset.mul_sum, sum_qBinom_qPochhammer_div_eq a x hb0 hq hax m,
        phi21_zero_term]; ring
  rw [QCalculus.deformedBasicHypergeom_def, ← tsum_congr hdiag, tsum_diag_eq_tsum_tsum hsumG]
  exact tsum_congr fun k ↦ by dsimp [G]; rw [tsum_mul_left, QCalculus.deformedQExp_eq_tsum]

/-- Disproof of literal Corollary 1 (`cimart.tex:1592`, LHS writing $a y$ for $b y$). -/
theorem phi21_transform_sum_phi11_cimart_false :
    QCalculus.phi21 ((1 : ℝ) / 2) 0 ((1 : ℝ) * 0) (1 / 2) ((1 : ℝ) * (1 / 4)) ≠
      ∑' k : ℕ, ((2 : ℝ) * (1 / 4)) ^ k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer ((1 : ℝ) * 0) (1 / 2) k) *
        QCalculus.phi11 0 ((1 : ℝ) * 0 * (1 / 2) ^ k) (1 / 2) ((1 : ℝ) * (1 / 4)) := by
  have hrep := deformedPhi21_transform_phi11 (1 : ℝ) (b := 2) (q := 1 / 2) (u := 1) (x := 0)
    (y := 1 / 4) (by norm_num) (by norm_num) (fun _ ↦ by simp) (Or.inr ⟨norm_one.le, by norm_num⟩)
  have hgeom : ∀ z : ℝ, ‖z‖ < 1 → QCalculus.phi21 ((1 : ℝ) / 2) 0 0 (1 / 2) z = (1 - z)⁻¹ :=
    fun z hz ↦ by
      rw [QCalculus.phi21_eq_tsum, tsum_congr fun k ↦ by
        rw [TauCeti.qPochhammer_zero_left, mul_one,
          div_self (qPochhammer_half_pos (1 / 2 : ℝ) (by norm_num) k).ne', one_mul],
        tsum_geometric_of_norm_lt_one hz]
  simp only [QCalculus.deformedBasicHypergeom_one_left, one_pow, one_mul, mul_zero, zero_mul,
    ← QCalculus.phi21_def, ← QCalculus.phi11_def, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    at hrep ⊢
  rw [hgeom (1 / 4) (by norm_num), ← hrep, hgeom (1 / 2) (by norm_num)]; norm_num

/-- Repaired Corollary 1 (`cimart.tex:1584-1601`) with $b y$ on the left-hand side. -/
theorem phi21_transform_sum_phi11 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) (hby : ‖b * y‖ < 1) :
    QCalculus.phi21 (a / b) 0 (a * x) q (b * y) =
      ∑' k : ℕ, ((b * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
        QCalculus.phi11 0 (a * x * q ^ k) q (a * y) := by
  simpa only [one_pow, one_mul, QCalculus.deformedBasicHypergeom_one_left, QCalculus.phi21_def,
    QCalculus.phi11_def] using
    deformedPhi21_transform_phi11 a hb0 hq hax (u := 1) (Or.inr ⟨norm_one.le, hby⟩)

/-- Repaired Corollary 2 (`cimart.tex:1603-1620`) with $b x$ restored in ${}_1\phi_1$. -/
theorem phi21_transform_phi11 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) (hby : ‖b * y‖ < 1) :
    QCalculus.phi21 (a / b) 0 (a * x) q (b * y) =
      (TauCeti.qPochhammerInf (b * y) q)⁻¹ * QCalculus.phi11 (b * x) (a * x) q (a * y) := by
  have h := deformedPhi21_transform_deformedQExp a hb0 hq hax (u := 1) (Or.inr ⟨norm_one.le, hby⟩)
  simp only [QCalculus.deformedBasicHypergeom_one_left, one_mul, one_pow,
    QCalculus.deformedQExp_one_mid hq hby, tsum_mul_right] at h
  rw [QCalculus.phi21_def, h, QCalculus.phi11_eq_tsum,
    mul_comm _ (TauCeti.qPochhammerInf (b * y) q)⁻¹]
  exact congrArg ((TauCeti.qPochhammerInf (b * y) q)⁻¹ * ·)
    (tsum_congr fun k ↦ by rw [neg_mul, neg_pow (a * y) k]; ring)

/-- Disproof of literal Corollary 2 (`cimart.tex:1614`, omitting $b x$ in ${}_1\phi_1$). -/
theorem phi21_transform_phi11_cimart_false :
    QCalculus.phi21 ((1 / 2 : ℝ) / (1 / 2)) 0 ((1 / 2 : ℝ) * 1) (1 / 2)
        ((1 / 2 : ℝ) * -(1 / 2)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * -(1 / 2)) (1 / 2))⁻¹ *
        QCalculus.phi11 0 ((1 / 2 : ℝ) * 1) (1 / 2) ((1 / 2 : ℝ) * -(1 / 2)) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hqp := qPochhammer_half_pos (1 / 2) (by norm_num)
  have hb : ∀ j : Fin 1, ∀ k : ℕ, ![(1 / 2 : ℝ)] j * (1 / 2 : ℝ) ^ k ≠ 1 := fun j k ↦ by
    fin_cases j; exact mul_pow_ne_one (by norm_num) hq k
  have hLHS : QCalculus.phi21 ((1 / 2 : ℝ) / (1 / 2)) 0 ((1 / 2 : ℝ) * 1) (1 / 2)
      ((1 / 2 : ℝ) * -(1 / 2)) = 1 := by rw [QCalculus.phi21_eq_tsum, div_self (by norm_num),
    tsum_eq_single 0 fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [TauCeti.qPochhammer_one_left_succ]]; simp
  have hrep := phi21_transform_phi11 (1 / 2 : ℝ) (b := 1 / 2) (q := 1 / 2) (x := 1) (y := -(1 / 2))
    (by norm_num) hq (fun k h ↦ hb 0 k (by simpa using h)) (by norm_num)
  rw [hLHS, mul_one, show (1 / 2 : ℝ) * -(1 / 2) = -(1 / 4) by norm_num] at hrep
  have hpos0 : ∀ k, 0 < QCalculus.basicHypergeomTerm ![0] ![(1 / 2 : ℝ)] (1 / 2) (-(1 / 4)) k :=
    fun k ↦ by
      simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Matrix.cons_val_zero,
        TauCeti.qPochhammer_zero_left, show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl,
        zpow_one]
      have h14 : (-1 : ℝ) ^ k * (-(1 / 4 : ℝ)) ^ k = (1 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have := hqp k
      convert (by positivity : 0 < (1 / 2 : ℝ) ^ k.choose 2 * (1 / 4 : ℝ) ^ k /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k) ^ 2) using 1; rw [← h14, sq]; ring
  have hrel : ∀ k, QCalculus.basicHypergeomTerm ![(1 / 2 : ℝ)] ![1 / 2] (1 / 2) (-(1 / 4)) k =
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k *
        QCalculus.basicHypergeomTerm ![0] ![1 / 2] (1 / 2) (-(1 / 4)) k := fun k ↦ by
    simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Matrix.cons_val_zero,
      TauCeti.qPochhammer_zero_left]; field_simp [(hqp k).ne']
  have hs11 := fun a ↦ QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 1) (le_refl 1) a
    (b := ![(1 / 2 : ℝ)]) hq hb (-(1 / 4))
  have hlt : QCalculus.phi11 (1 / 2 : ℝ) (1 / 2) (1 / 2) (-(1 / 4)) <
      QCalculus.phi11 0 (1 / 2) (1 / 2) (-(1 / 4)) := (hs11 ![(1 / 2 : ℝ)]).tsum_lt_tsum (fun k ↦ by
      rw [hrel]; exact mul_le_of_le_one_left (hpos0 _).le
        (qPochhammer_half_le_one (by norm_num) (by norm_num) k)) (i := 1) (by
      rw [hrel]; have := hpos0 1; rw [show TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 1 = 1 / 2 by
        simp [TauCeti.qPochhammer_one]; norm_num]; linarith) (hs11 ![(0 : ℝ)])
  have hinf : 0 < TauCeti.qPochhammerInf (-(1 / 4 : ℝ)) (1 / 2) := lt_of_le_of_ne
    (ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (-(1 / 4 : ℝ))) (Filter.Eventually.of_forall
      fun k ↦ (qPochhammer_half_pos (-(1 / 4)) (by norm_num) k).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)).symm
  have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hinf)
  rw [← hrep] at hmul; rw [hLHS, mul_one, show (1 / 2 : ℝ) * -(1 / 2) = -(1 / 4) by norm_num]
  exact hmul.ne

/-- Corollary 3 (`cimart.tex:1622-1639`): specialization $u = q$ of `eqn_e-phi2`. -/
theorem phi11_transform_sum_phi01 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1) (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) :
    QCalculus.phi11 (a / b) (a * x) q (-(b * y)) =
      ∑' k : ℕ, q ^ (k.choose 2) *
        ((b * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
        QCalculus.phi01 (a * x * q ^ k) q (-(q ^ k * a * y)) := by
  have h := deformedPhi21_transform_phi11 a hb0 hq hax (u := q) (y := y) (Or.inl hq)
  have h1 : (![a / b, 0] : Fin 2 → 𝕜) = Fin.snoc ![a / b] 0 := by ext i; fin_cases i <;> rfl
  have h0 : (![0] : Fin 1 → 𝕜) = Fin.snoc ![] 0 := by ext i; fin_cases i; rfl
  rw [h1, deformedBasicHypergeom_snoc_zero (le_refl 1), ← QCalculus.phi11_def] at h
  rw [h]; exact tsum_congr fun k ↦ by
    rw [h0, deformedBasicHypergeom_snoc_zero (Nat.zero_le 1), ← QCalculus.phi01_def]

/-- Disproof of literal Corollary 4 (`cimart.tex:1650-1656`, wrong signs and missing $b x$). -/
theorem phi11_transform_phi12_cimart_false :
    QCalculus.phi11 ((1 : ℝ) / 1) ((1 : ℝ) * (1 / 2)) (1 / 4) (-((1 : ℝ) * (1 / 2))) ≠
      TauCeti.qPochhammerInf ((1 : ℝ) * (1 / 2)) (1 / 4) *
        QCalculus.basicHypergeom ![0] ![(1 : ℝ) * (1 / 2), (1 : ℝ) * (1 / 2)] (1 / 4)
          ((1 : ℝ) * (1 / 2)) := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hLHS : QCalculus.phi11 ((1 : ℝ) / 1) ((1 : ℝ) * (1 / 2)) (1 / 4)
      (-((1 : ℝ) * (1 / 2))) = 1 := by rw [QCalculus.phi11_eq_tsum, div_self (by norm_num),
    tsum_eq_single 0 fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [TauCeti.qPochhammer_one_left_succ]]; simp
  have h13 : ∀ m : ℕ, (1 / 3 : ℝ) + 2 / 3 * (1 / 4 : ℝ) ^ m ≤
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4) m := Nat.rec (by norm_num) fun m ih ↦ by
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
    have : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [TauCeti.qPochhammer_succ, pow_succ]; nlinarith
  have hinf_ge : (1 / 3 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 2) (1 / 4) :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (1 / 2 : ℝ)) (Filter.Eventually.of_forall fun m ↦
      by linarith [h13 m, show (0 : ℝ) ≤ 2 / 3 * (1 / 4 : ℝ) ^ m by positivity])
  have hb : ∀ j : Fin 2, ∀ k : ℕ, ![(1 / 2 : ℝ), 1 / 2] j * (1 / 4 : ℝ) ^ k ≠ 1 := fun j k ↦ by
    fin_cases j <;> exact mul_pow_ne_one (by norm_num) hq k
  have hsum_ge := (QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 2) (by omega)
    ![(0 : ℝ)] hq hb (1 / 2)).sum_le_tsum (Finset.range 2) fun k _ ↦ by
      simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
        show ((1 : ℤ) + (2 : ℕ) - (1 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hqp4 (a : ℝ) (ha : a < 1) :=
        TauCeti.qPochhammer_pos (q := (1 / 4 : ℝ)) ha (by norm_num) (by norm_num) k
      have := hqp4 (1 / 4) (by norm_num); have := hqp4 (1 / 2) (by norm_num); positivity
  have hval : (∑ k ∈ Finset.range 2, QCalculus.basicHypergeomTerm ![0] ![(1 / 2 : ℝ), 1 / 2]
      (1 / 4) (1 / 2) k) = 11 / 3 := by
    simp [Finset.sum_range_succ, QCalculus.basicHypergeomTerm_def, TauCeti.qPochhammer_one]
    norm_num
  rw [hLHS, one_mul, QCalculus.basicHypergeom_def]; nlinarith

/-- Repaired Corollary 4 (`cimart.tex:1641-1658`) with signs and $b x$ restored. -/
theorem phi11_transform_phi12 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) (hby : ∀ j : ℕ, -(b * y) * q ^ j ≠ 1) :
    QCalculus.phi11 (a / b) (a * x) q (-(b * y)) =
      TauCeti.qPochhammerInf (-(b * y)) q *
        QCalculus.basicHypergeom ![b * x] ![a * x, -(b * y)] q (-(a * y)) := by
  have h := deformedPhi21_transform_deformedQExp a hb0 hq hax (u := q) (y := y) (Or.inl hq)
  have h1 : (![a / b, 0] : Fin 2 → 𝕜) = Fin.snoc ![a / b] 0 := by ext i; fin_cases i <;> rfl
  rw [h1, deformedBasicHypergeom_snoc_zero (le_refl 1), ← QCalculus.phi11_def] at h
  rw [h, QCalculus.basicHypergeom_def, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  rw [show q ^ k * b * y = -(-(b * y) * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    qPochhammerInf_split hq hby k]
  simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    show ((1 : ℤ) + (2 : ℕ) - (1 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have hneg : ((-1 : 𝕜) ^ k * q ^ k.choose 2) ^ 2 = (q * q) ^ k.choose 2 := by
    rw [mul_pow, sq ((-1 : 𝕜) ^ k), neg_one_pow_sq_mul', one_mul, mul_pow, ← pow_mul,
      mul_comm _ 2, two_mul, pow_add]
  rw [hneg, neg_pow (a * y) k, neg_mul, neg_pow]; ring

/-- Repaired Corollary 5 (`cimart.tex:1660-1678`): specialization $u = q^2$, $y \mapsto q y$. -/
theorem phi12_transform_sum_phi02_and_rogersRamanujanQExp {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (a : 𝕜) {b q x y : 𝕜} (hb0 : b ≠ 0) (hq : ‖q‖ < 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) :
    QCalculus.basicHypergeom ![a / b] ![a * x, 0] q (q * b * y) =
        ∑' k : ℕ, q ^ (k ^ 2) *
          ((b * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
          QCalculus.basicHypergeom ![] ![a * x * q ^ k, 0] q (q ^ (2 * k + 1) * a * y) ∧
      QCalculus.basicHypergeom ![a / b] ![a * x, 0] q (q * b * y) =
        ∑' k : ℕ, q ^ ((3 * k ^ 2 - k) / 2) *
          (TauCeti.qPochhammer (b * x) q k * (-a * y) ^ k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
          QCalculus.rogersRamanujanQExp q (q ^ (2 * k) * b * y) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1 := deformedPhi21_transform_phi11 a hb0 hq hax (u := q ^ 2) (y := q * y) (Or.inl hq2)
  have h2 := deformedPhi21_transform_deformedQExp a hb0 hq hax (u := q ^ 2) (y := q * y)
    (Or.inl hq2)
  have hL : QCalculus.deformedBasicHypergeom ![a / b, 0] ![a * x] q (q ^ 2) (b * (q * y)) =
      QCalculus.basicHypergeom ![a / b] ![a * x, 0] q (q * b * y) := by
    rw [show b * (q * y) = q * (b * y) by ring,
      QCalculus.deformedBasicHypergeom_sq_mul_eq_basicHypergeom]
    exact tsum_congr fun n ↦ by simp [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two,
      Fin.prod_univ_three, TauCeti.qPochhammer_zero_left, mul_assoc]
  rw [hL] at h1 h2
  refine ⟨h1.trans (tsum_congr fun k ↦ ?_), h2.trans (tsum_congr fun k ↦ ?_)⟩
  · rw [show (q ^ 2) ^ k * a * (q * y) = q * (q ^ (2 * k) * a * y) by rw [← pow_mul]; ring,
      deformedPhi11_zero_sq_eq_phi02, show q * (q ^ (2 * k) * a * y) = q ^ (2 * k + 1) * a * y by
        rw [pow_succ']; ring, ← pow_mul, show b * (q * y) = q * (b * y) by ring, mul_pow,
      ← two_mul_choose_two_add'' k, pow_add]; ring
  · rw [show (q ^ 2) ^ k * b * (q * y) = q * (q ^ (2 * k) * b * y) by rw [← pow_mul]; ring,
      ← QCalculus.rogersRamanujanQExp_def, show q ^ 2 * q = q ^ 3 by ring, ← pow_mul,
      mul_comm (3 : ℕ), show -a * (q * y) = q * (-a * y) by ring, mul_pow,
      ← three_mul_choose_two_add' k, pow_add]; ring

/-- Disproof of first Cor. 5 formula (`cimart.tex:1674`, $q^{2 k} a y$ vs $q^{2 k + 1} a y$). -/
theorem phi12_transform_sum_phi02_cimart_false :
    QCalculus.basicHypergeom ![(-1 : ℝ) / 1] ![(-1 : ℝ) * 0, 0] (1 / 2)
        ((1 / 2) * 1 * (1 / 2)) ≠
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k ^ 2) * ((1 : ℝ) * (1 / 2)) ^ k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer ((-1 : ℝ) * 0) (1 / 2) k) *
        QCalculus.basicHypergeom ![] ![(-1 : ℝ) * 0 * (1 / 2) ^ k, 0] (1 / 2)
          ((1 / 2 : ℝ) ^ (2 * k) * (-1) * (1 / 2)) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hqp := qPochhammer_half_pos (1 / 2) (by norm_num)
  have hrep := (phi12_transform_sum_phi02_and_rogersRamanujanQExp (-1 : ℝ) (b := 1) (q := 1 / 2)
    (x := 0) (y := 1 / 2) (by norm_num) hq (fun _ ↦ by simp)).1
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (3 * n.choose 2) / TauCeti.qPochhammer (1 / 2) (1 / 2) n
  let f : ℝ → ℝ := fun z ↦ ∑' n, c n * z ^ n
  have hterm : ∀ z n, QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (-z) n =
      c n * z ^ n := fun z n ↦ by
    simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (2 : ℕ) - (0 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, mul_pow,
      neg_pow z n, neg_one_pow_three', ← pow_mul (1 / 2 : ℝ) (n.choose 2) 3, mul_comm _ 3]
    have h1 := neg_one_pow_sq_mul' (R := ℝ) n; dsimp [c]; linear_combination (c n * z ^ n) * h1
  have hsum : ∀ z : ℝ, Summable fun n ↦ c n * z ^ n := fun z ↦
    (QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 2) (by omega) ![] hq
      (fun j _ ↦ by fin_cases j <;> simp) (-z)).congr (hterm z)
  have hcmp : ∀ {z₁ z₂}, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 → 0 < f z₁ ∧ f z₁ ≤ f z₂ :=
    tsum_half_series_mono (fun n ↦ by have := hqp n; dsimp [c]; positivity) (by simp [c])
      fun z _ ↦ hsum z
  let G : ℕ → ℕ → ℝ := fun j k ↦ (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ k /
      TauCeti.qPochhammer (1 / 2) (1 / 2) k * f ((1 / 2 : ℝ) ^ (2 * k + j))
  have hpos : ∀ j k, 0 < G j k := fun j k ↦ by
    have := hqp k; have := (hcmp (by positivity) (half_pow_le_one (2 * k + j)) le_rfl).1
    dsimp [G]; positivity
  obtain ⟨C₁, _, hinv1⟩ := inv_qPochhammer_half_bound (1 / 2) (by norm_num)
  have hs1 : Summable (G 1) := Summable.of_nonneg_of_le (fun k ↦ (hpos 1 k).le) (fun k ↦ by
    obtain ⟨hb1, hb2⟩ := hcmp (by positivity) (half_pow_le_one (2 * k + 1)) le_rfl
    have := hqp k; have := half_pow_le_one (k ^ 2); have := hinv1 k; have := hb1.le
    dsimp [G]; rw [div_eq_mul_inv]
    exact (show _ ≤ 1 * (1 / 2 : ℝ) ^ k * C₁ * f 1 by gcongr).trans_eq (by ring))
    ((summable_half_mul C₁).mul_right (f 1))
  have hle : ∀ k : ℕ, G 2 k ≤ G 1 k := fun k ↦ by
    have := hqp k; refine mul_le_mul_of_nonneg_left (hcmp (by positivity) ?_
      (half_pow_le_one _)).2 (by positivity)
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have hlt0 : G 2 0 < G 1 0 := by
    dsimp [G, f]; simp only [pow_zero, TauCeti.qPochhammer_zero, mul_one, div_one, one_mul]
    refine (hsum _).tsum_lt_tsum (fun n ↦ ?_) (i := 1) (by
      simp [c, TauCeti.qPochhammer_one]; norm_num) (hsum _)
    simp only [c]; have := hqp n; have h21 : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 1 := by norm_num
    gcongr
  rw [hrep]
  refine tsum_ne_of_eq_of_lt (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ (hpos 2 k).le) hle hlt0 hs1
  · simp only [mul_zero, zero_mul, TauCeti.qPochhammer_zero_left, mul_one, one_mul]
    rw [show (1 / 2 : ℝ) ^ (2 * k + 1) * -1 * (1 / 2) = -((1 / 2 : ℝ) ^ (2 * k + 2)) by
      rw [pow_succ']; ring, QCalculus.basicHypergeom_def, tsum_congr (hterm _)]; dsimp [G, f]; ring
  · simp only [mul_zero, zero_mul, TauCeti.qPochhammer_zero_left, mul_one, one_mul]
    rw [show (1 / 2 : ℝ) ^ (2 * k) * (-1) * (1 / 2) = -((1 / 2 : ℝ) ^ (2 * k + 1)) by
      rw [pow_succ']; ring, QCalculus.basicHypergeom_def, tsum_congr (hterm _)]

/-- Disproof of second formula of Corollary 5 (`cimart.tex:1676`, omitting $(b x; q)_k$). -/
theorem phi12_transform_sum_rogersRamanujanQExp_cimart_false :
    QCalculus.basicHypergeom ![(-1 : ℝ) / 1] ![(-1 : ℝ) * (1 / 2), 0] (1 / 2)
        ((1 / 2) * 1 * (1 / 2)) ≠
      ∑' k : ℕ, (1 / 2 : ℝ) ^ ((3 * k ^ 2 - k) / 2) * (-(-1 : ℝ) * (1 / 2)) ^ k /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k *
            TauCeti.qPochhammer ((-1 : ℝ) * (1 / 2)) (1 / 2) k) *
        QCalculus.rogersRamanujanQExp (1 / 2) ((1 / 2 : ℝ) ^ (2 * k) * 1 * (1 / 2)) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hqp1 := qPochhammer_half_pos (1 / 2) (by norm_num)
  have hqp2 := qPochhammer_half_pos (-(1 / 2)) (by norm_num)
  have hrep := (phi12_transform_sum_phi02_and_rogersRamanujanQExp (-1 : ℝ) (b := 1) (q := 1 / 2)
    (x := 1 / 2) (y := 1 / 2) (by norm_num) hq (fun j ↦ by
      rw [show (-1 : ℝ) * (1 / 2) = -(1 / 2) by ring]; exact mul_pow_ne_one (by norm_num) hq j)).2
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n ^ 2) / TauCeti.qPochhammer (1 / 2) (1 / 2) n
  let R : ℝ → ℝ := QCalculus.rogersRamanujanQExp (1 / 2)
  have hR_eq : ∀ z : ℝ, R z = ∑' n, c n * z ^ n := fun z ↦ by
    dsimp [R]; rw [QCalculus.rogersRamanujanQExp_eq_tsum]
    exact tsum_congr fun n ↦ by dsimp [c]; ring
  have hrr_le : ∀ z, 0 ≤ z → z ≤ 1 → 0 < R z ∧ R z ≤ R 1 := fun z hz0 hz1 ↦ by
    simpa only [← hR_eq] using tsum_half_series_mono (c := c)
      (fun n ↦ by have := hqp1 n; dsimp [c]; positivity) (by simp [c])
      (fun w _ ↦ ((QCalculus.summable_norm_deformedQExpTerm (q := (1 / 2 : ℝ))
        (u := (1 / 2) ^ 2) (z := (1 / 2) * w) hq (Or.inl (by norm_num))).of_norm).congr fun n ↦ by
        rw [QCalculus.deformedQExpTerm_def, ← pow_mul, mul_pow, mul_div_assoc', ← mul_assoc,
          ← pow_add, two_mul_choose_two_add'']; dsimp [c]; ring) hz0 hz1 le_rfl
  let A : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ ((3 * k ^ 2 - k) / 2) * (1 / 2 : ℝ) ^ k /
      (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (-(1 / 2)) (1 / 2) k) *
      R ((1 / 2 : ℝ) ^ (2 * k + 1))
  have hA_pos : ∀ k : ℕ, 0 < A k := fun k ↦ by
    have := hqp1 k; have := hqp2 k
    have := (hrr_le ((1 / 2 : ℝ) ^ (2 * k + 1)) (by positivity) (half_pow_le_one _)).1
    dsimp [A]; positivity
  obtain ⟨C₁, _, hinv1⟩ := inv_qPochhammer_half_bound (1 / 2) (by norm_num)
  obtain ⟨C₂, _, hinv2⟩ := inv_qPochhammer_half_bound (-(1 / 2)) (by norm_num)
  have hs_lit : Summable A := Summable.of_nonneg_of_le (fun k ↦ (hA_pos k).le) (fun k ↦ by
    obtain ⟨hb1, hb2⟩ := hrr_le ((1 / 2 : ℝ) ^ (2 * k + 1)) (by positivity) (half_pow_le_one _)
    have := hqp1 k; have := hqp2 k; have := half_pow_le_one ((3 * k ^ 2 - k) / 2)
    have := hinv1 k; have := hinv2 k; have := hb1.le; dsimp [A]; rw [div_eq_mul_inv, mul_inv]
    exact (show _ ≤ 1 * (1 / 2 : ℝ) ^ k * (C₁ * C₂) * R 1 by gcongr).trans_eq (by ring))
    ((summable_half_mul (C₁ * C₂)).mul_right (R 1))
  rw [hrep]
  refine tsum_ne_of_eq_of_lt (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ mul_nonneg (hqp1 k).le
    (hA_pos k).le) (fun k ↦ mul_le_of_le_one_left (hA_pos k).le (qPochhammer_half_le_one
      (by norm_num) (by norm_num) k)) (i := 1) (by have := hA_pos 1; rw [show TauCeti.qPochhammer
        (1 / 2 : ℝ) (1 / 2) 1 = 1 / 2 by simp [TauCeti.qPochhammer_one]; norm_num]; linarith) hs_lit
  · dsimp [A, R]; rw [one_mul, mul_one, ← pow_succ, show (- -1 : ℝ) * (1 / 2) = 1 / 2 by norm_num,
      show (-1 : ℝ) * (1 / 2) = -(1 / 2) by ring]; ring
  · dsimp [A, R]; rw [mul_one, ← pow_succ, show (- -1 : ℝ) * (1 / 2) = 1 / 2 by norm_num,
      show (-1 : ℝ) * (1 / 2) = -(1 / 2) by ring]

/-- Algebraic square-root form of Corollary 6 (`cimart.tex:1680-1698`). -/
theorem phi33_transform_sum_phi13_of_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q sqq sab sax x y : 𝕜} (sc : ℕ → 𝕜) (hb0 : b ≠ 0) (hq : ‖q‖ < 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) (hsq : sqq ^ 2 = q) (hsab : sab ^ 2 = a / b)
    (hsax : sax ^ 2 = a * x) (hsc : ∀ k : ℕ, sc k ^ 2 = a * x * q ^ k) :
    QCalculus.basicHypergeom ![sab, -sab, 0] ![sax, -sax, -sqq] sqq (-(b * y)) =
      ∑' k : ℕ, sqq ^ (k.choose 2) *
        ((b * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
        QCalculus.basicHypergeom ![0] ![sc k, -(sc k), -sqq] sqq (sqq ^ k * a * y) := by
  have hsq_lt : ‖sqq‖ < 1 :=
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa [← norm_pow, hsq] using hq)
  have h := deformedPhi21_transform_phi11 a hb0 hq hax (u := sqq) (y := y) (Or.inl hsq_lt)
  have hex := QCalculus.deformedBasicHypergeom_exton_eq_basicHypergeom (r := 1)
    (a := ![a / b, 0]) (b := ![a * x]) hsq (sa := ![sab, 0]) (sb := ![sax])
    (fun i ↦ by fin_cases i <;> simp [hsab]) (fun j ↦ by fin_cases j; simp [hsax]) (b * y)
  have hlhs : QCalculus.deformedBasicHypergeom ![a / b, 0] ![a * x] q sqq (b * y) =
      QCalculus.basicHypergeom ![sab, -sab, 0] ![sax, -sax, -sqq] sqq (-(b * y)) := by
    rw [hex]; exact tsum_congr fun n ↦ by simp [QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_four, Fin.prod_univ_three, Fin.snoc, TauCeti.qPochhammer_zero_left]
  rw [hlhs] at h; rw [h]
  exact tsum_congr fun k ↦ by rw [deformedPhi11_zero_sq_eq_phi13 hsq (hsc k)]

/-- Corollary 6 (`cimart.tex:1680-1698`) over `ℂ` at $u = \sqrt{q}$. -/
theorem phi33_transform_sum_phi13 (a : ℂ) {b q x y : ℂ} (hb0 : b ≠ 0) (hq : ‖q‖ < 1)
    (hax : ∀ j : ℕ, a * x * q ^ j ≠ 1) :
    let sqq : ℂ := q ^ (1 / 2 : ℂ)
    let sab : ℂ := (a / b) ^ (1 / 2 : ℂ)
    let sax : ℂ := (a * x) ^ (1 / 2 : ℂ)
    QCalculus.basicHypergeom ![sab, -sab, 0] ![sax, -sax, -sqq] sqq (-(b * y)) =
      ∑' k : ℕ, q ^ ((1 / 2 : ℂ) * (k.choose 2 : ℂ)) *
        ((b * y) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * x) q k)) *
        QCalculus.basicHypergeom ![0]
          ![(a * x * q ^ k) ^ (1 / 2 : ℂ), -((a * x * q ^ k) ^ (1 / 2 : ℂ)), -sqq]
          sqq (q ^ ((k : ℂ) / 2) * a * y) := by
  have h := phi33_transform_sum_phi13_of_sq a (y := y) (fun k ↦ (a * x * q ^ k) ^ (1 / 2 : ℂ))
    hb0 hq hax (cpow_half_sq'' q) (cpow_half_sq'' (a / b)) (cpow_half_sq'' (a * x))
    (fun k ↦ cpow_half_sq'' (a * x * q ^ k))
  dsimp only; rw [h]; exact tsum_congr fun k ↦ by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul, mul_comm (k.choose 2 : ℂ) (1 / 2 : ℂ),
      show (k : ℂ) * (1 / 2 : ℂ) = (k : ℂ) / 2 by ring]

/-- Corollary 7 (`cimart.tex:1700-1717`): ${}_1\phi_2$-to-${}_2\phi_1$ transformation from
`mehler_cauchyPoly` (`eqn_mehlerPP`). -/
theorem phi12_transform_phi21 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t x y : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (htx : ∀ k : ℕ, t * x * q ^ k ≠ 1) (hty : ∀ k : ℕ, t * y * q ^ k ≠ 1) :
    QCalculus.basicHypergeom ![t] ![t * x, t * y] q (t * x * y) =
      (TauCeti.qPochhammerInf t q /
          (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (t * y) q)) *
        QCalculus.phi21 x y 0 q t := by
  have hm := mehler_cauchyPoly (q := q) (t := t) (x := 1) (y := x) (z := 1) (w := y) hq
    (by simpa only [mul_one] using ht) (fun k ↦ by simpa only [mul_one] using hty k)
    (fun k ↦ by simpa only [mul_one] using htx k)
  simp only [mul_one, cauchyPoly_one_left] at hm
  have hlhs : (∑' n : ℕ, TauCeti.qPochhammer x q n * TauCeti.qPochhammer y q n *
      (t ^ n / TauCeti.qPochhammer q q n)) = QCalculus.phi21 x y 0 q t := by
    rw [QCalculus.phi21_eq_tsum]; exact tsum_congr fun n ↦ by
      rw [TauCeti.qPochhammer_zero_left, mul_one]; ring
  have hswap : QCalculus.basicHypergeom ![t] ![t * y, t * x] q (t * x * y) =
      QCalculus.basicHypergeom ![t] ![t * x, t * y] q (t * x * y) := tsum_congr fun k ↦ by
    simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; rw [mul_comm (TauCeti.qPochhammer (t * y) q k)]
  rw [hlhs, hswap, mul_comm (TauCeti.qPochhammerInf (t * y) q)] at hm; rw [hm]
  field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht,
    TauCeti.qPochhammerInf_ne_zero hq htx, TauCeti.qPochhammerInf_ne_zero hq hty]

end Papers.arxiv_2409_06878
