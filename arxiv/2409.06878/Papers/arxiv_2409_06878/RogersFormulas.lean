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

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 6.6: Rogers-Type Formulas for Deformed Homogeneous Polynomials

Formalization of Section 6.6 (`cimart.tex:1719-1921`) of Ronald
Orozco López, *Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7):

1. General Rogers-type bilinear generating formula (`theo_rogers`), together with absolute product
   summability and `HasSum` over `ℕ × ℕ` (`summable_rogers_prod`, `hasSum_rogers_prod`,
   `summable_rogers_rhs_prod`, `hasSum_rogers_rhs_prod`).
2. Corollary 9 (`coro9`, $v = w = 1$) and all five specializations to $\mathrm{h}_n(x \mid q)$,
   $\mathrm{r}_n(x, y \mid q)$, $\mathrm{P}_n(x, y)$, $\mathrm{S}_n(x, y; q)$, and
   $\mathrm{E}_n(x, y; q)$.
3. Corollary 10 (`coro10`, $v = 1$, $w = q$, $s \mapsto -s$) and all four specializations,
   including standard-axiom disproofs and repairs for the sign discrepancies in the
   $\mathrm{P}_n$ and $\mathrm{E}_n$ formulas.
4. Corollary 24 (`coro24`, $v = w = q$, $t \mapsto -t$, $s \mapsto -s$) and all four
   specializations, including a standard-axiom disproof and repair for the exponent and sign
   discrepancies in the $\mathrm{P}_n$ formula.

## Main declarations

* `summable_rogers_prod`, `hasSum_rogers_prod`, `summable_rogers_rhs_prod`,
  `hasSum_rogers_rhs_prod`, `theo_rogers`.
* `coro9`, `coro9_rogersSzegoUnivar`, `coro9_rogersSzego`, `coro9_cauchyPoly`,
  `coro9_homogStieltjesWigert`, `coro9_extonPoly`.
* `coro10`, `coro10_rogersSzego`, `coro10_cauchyPoly_cimart_false`, `coro10_cauchyPoly`,
  `coro10_homogStieltjesWigert`, `coro10_extonPoly_cimart_false`, `coro10_extonPoly`.
* `coro24`, `coro24_rogersSzego`, `coro24_cauchyPoly_cimart_false`, `coro24_cauchyPoly`,
  `coro24_homogStieltjesWigert`, `coro24_extonPoly`.
* `rogersFormulas_nonvacuity`.

## Source correspondence

* `cimart.tex:1721-1734` (`theo_rogers`): `summable_rogers_prod`, `hasSum_rogers_prod`,
  `summable_rogers_rhs_prod`, `hasSum_rogers_rhs_prod`, `theo_rogers`.
* `cimart.tex:1736-1784` (`coro9` and bullets 1--5): `coro9`, `coro9_rogersSzegoUnivar`,
  `coro9_rogersSzego`, `coro9_cauchyPoly`, `coro9_homogStieltjesWigert`, `coro9_extonPoly`.
* `cimart.tex:1786-1852` (`coro10` and bullets 1--4): `coro10`, `coro10_rogersSzego`,
  `coro10_cauchyPoly_cimart_false`, `coro10_cauchyPoly`, `coro10_homogStieltjesWigert`,
  `coro10_extonPoly_cimart_false`, `coro10_extonPoly`.
* `cimart.tex:1854-1921` (`coro24` and bullets 1--4): `coro24`, `coro24_rogersSzego`,
  `coro24_cauchyPoly_cimart_false`, `coro24_cauchyPoly`, `coro24_homogStieltjesWigert`,
  `coro24_extonPoly`.

## Formalization Notes

* `cimart.tex:1818-1824` (`coro10` bullet 2, $\mathrm{P}_n$): writes $+(t y)^k$ and $-(q^k s y)$
  instead of $(-t y)^k$ and $+(q^k s y)$; refuted in `coro10_cauchyPoly_cimart_false` and repaired
  in `coro10_cauchyPoly`.
* `cimart.tex:1849` (`coro10` bullet 4, $\mathrm{E}_n$): writes $-(q^{k / 2} s y)$ instead of
  $+(q^{k / 2} s y)$; refuted in `coro10_extonPoly_cimart_false` and repaired in
  `coro10_extonPoly`.
* `cimart.tex:1886-1892` (`coro24` bullet 2, $\mathrm{P}_n$): writes $q^{k^2}$, $(-t y)^k$, and
  $-(q^k s y)$ instead of $q^{k (k - 1)}$, $(t y)^k$, and $+(q^k s y)$; refuted in
  `coro24_cauchyPoly_cimart_false` and repaired in `coro24_cauchyPoly`.
-/

public section

namespace Papers.arxiv_2409_06878

section PrivateHelpers

private lemma rogersSzegoUnivar_eq_deformedHomogPoly' {R : Type*} [CommSemiring R] (x q : R)
    (n : ℕ) : rogersSzegoUnivar x q n = deformedHomogPoly 1 x 1 q n := by
  rw [rogersSzegoUnivar_def, deformedHomogPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma extonPoly_eq_deformedHomogPoly' (x y q : ℂ) (n : ℕ) :
    extonPoly x y q n = deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q n := by
  rw [extonPoly_def, deformedHomogPoly_def]

private lemma norm_pow_mul_lt_one' {𝕜 : Type*} [NormedField 𝕜] {q c : 𝕜} (hq : ‖q‖ < 1)
    (hc : ‖c‖ < 1) (k : ℕ) : ‖c * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hc

private lemma qPochhammerInf_split_div' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ k) q = TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q k :=
  eq_div_of_mul_eq (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j)
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k])

private lemma inv_qPochhammerInf_split_div' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (k : ℕ) :
    (TauCeti.qPochhammerInf (c * q ^ k) q)⁻¹ =
      TauCeti.qPochhammer c q k / TauCeti.qPochhammerInf c q := by
  refine eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc) ?_
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k, mul_comm, mul_inv_cancel_right₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_mul_lt_one' hq hc k))]

private lemma deformedPhi11_zero_term' {𝕜 : Type*} [NormedField 𝕜] (c q u z : 𝕜) (n : ℕ) :
    QCalculus.deformedBasicHypergeomTerm ![0] ![c] q u z n =
      (u * q) ^ (n.choose 2) * (TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n)⁻¹ *
        ((-1 : 𝕜) ^ n * z ^ n) := by
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  rw [mul_pow u q, div_eq_mul_inv]; ring

private lemma two_mul_choose_two_eq (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]

private lemma two_mul_choose_two_add_id (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  have h := two_mul_choose_two_eq k
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel] at h; nlinarith

private lemma three_mul_choose_two_add_eq (k : ℕ) :
    3 * k.choose 2 + k = (3 * k ^ 2 - k) / 2 := by
  have h2 := two_mul_choose_two_eq k
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at h2
    rw [show 3 * (m + 1) ^ 2 - (m + 1) = 2 * (3 * (m + 1).choose 2 + (m + 1)) from
      Nat.sub_eq_of_eq_add (by nlinarith), Nat.mul_div_cancel_left _ (by norm_num)]

private lemma norm_cpow_half_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  have hnorm : ‖q ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by
    rw [← norm_pow, ← Complex.cpow_nat_mul]; simpa [mul_comm] using hq
  by_contra h
  push Not at h
  have h1 : (1 : ℝ) ≤ ‖q ^ (1 / 2 : ℂ)‖ ^ 2 := by nlinarith
  linarith

private lemma cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma neg_one_pow_three {R : Type*} [CommRing R] (n : ℕ) :
    ((-1 : R) ^ n) ^ 3 = (-1 : R) ^ n := by
  rw [pow_succ, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma deformedPhi11_zero_self_eq_phi01 {𝕜 : Type*} [NormedField 𝕜] (c q z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q q z = QCalculus.phi01 c q (-z) := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.phi01_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [deformedPhi11_zero_term', ← sq, ← pow_mul, two_mul_choose_two_eq, neg_pow z n,
    mul_comm (TauCeti.qPochhammer c q n), div_eq_mul_inv]

private lemma deformedPhi11_zero_sq_eq_phi02 {𝕜 : Type*} [NormedField 𝕜] (c q z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q (q ^ 2) z =
      QCalculus.basicHypergeom ![] ![c, 0] q z := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedPhi11_zero_term', QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one]
  rw [show ((1 : ℤ) + (2 : ℕ) - (0 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    mul_pow ((-1 : 𝕜) ^ n), neg_one_pow_three, ← pow_mul, mul_pow (q ^ 2) q, ← pow_mul,
    ← pow_add, show 2 * n.choose 2 + n.choose 2 = n.choose 2 * 3 by ring, div_eq_mul_inv]
  ring

private lemma deformedPhi11_zero_sq_eq_phi13 {𝕜 : Type*} [NormedField 𝕜] {q sqq c sc : 𝕜}
    (hsq : sqq ^ 2 = q) (hsc : sc ^ 2 = c) (z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q sqq z =
      QCalculus.basicHypergeom ![0] ![sc, -sc, -sqq] sqq z := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedPhi11_zero_term', QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_zero_left]
  have hden : TauCeti.qPochhammer sqq sqq n *
      (TauCeti.qPochhammer sc sqq n * TauCeti.qPochhammer (-sc) sqq n *
        TauCeti.qPochhammer (-sqq) sqq n) =
      TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n := by
    rw [show TauCeti.qPochhammer sqq sqq n * (TauCeti.qPochhammer sc sqq n *
          TauCeti.qPochhammer (-sc) sqq n * TauCeti.qPochhammer (-sqq) sqq n) =
        (TauCeti.qPochhammer sc sqq n * TauCeti.qPochhammer (-sc) sqq n) *
          (TauCeti.qPochhammer sqq sqq n * TauCeti.qPochhammer (-sqq) sqq n) by ring,
      ← QCalculus.qPochhammer_sq_sq sc sqq n, ← QCalculus.qPochhammer_sq_sq sqq sqq n, hsc, hsq]
  rw [show ((1 : ℤ) + (3 : ℕ) - (1 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    mul_pow ((-1 : 𝕜) ^ n), neg_one_pow_three, ← pow_mul, hden, ← hsq, mul_pow, ← pow_mul,
    one_div, show sqq ^ (n.choose 2) * sqq ^ (2 * n.choose 2) = sqq ^ (n.choose 2 * 3) by
      rw [← pow_add]; congr 1; ring]
  ring

private lemma norm_inv_qPochhammer_self_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤
      2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hinv : (TauCeti.qPochhammer q q n)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ n) q / TauCeti.qPochhammerInf q q :=
    inv_eq_of_mul_eq_one_right <| by
      rw [mul_div_assoc', ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n, div_self hq_inf]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hqqn : ‖q * q ^ n‖ ≤ 1 := by
    rw [← pow_succ', norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have hsub : ‖1 - q * q ^ n‖ ≤ 2 :=
    (norm_sub_le (1 : 𝕜) (q * q ^ n)).trans (by rw [norm_one]; linarith)
  have hexp : ‖q‖ * ‖q * q ^ n‖ / (1 - ‖q‖) ≤ 1 / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hqqn)
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q * q ^ n)).trans
    (mul_le_mul hsub (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by norm_num))

private lemma summable_norm_choose_two_mul_pow_real {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a < 1 ∨ (a ≤ 1 ∧ b < 1)) : Summable fun k : ℕ ↦ a ^ (k.choose 2) * b ^ k := by
  have hab' : ‖a‖ < 1 ∨ (‖a‖ ≤ 1 ∧ ‖b‖ < 1) :=
    hab.imp (fun h ↦ by rwa [Real.norm_of_nonneg ha0])
      (fun ⟨h1, h2⟩ ↦ ⟨by rwa [Real.norm_of_nonneg ha0], by rwa [Real.norm_of_nonneg hb0]⟩)
  refine (QCalculus.summable_norm_deformedQExpTerm (q := (0 : ℝ)) (by norm_num) hab').congr
    fun k ↦ ?_
  simp [QCalculus.deformedQExpTerm_def, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]

private def antidiagonalSigmaEquiv' : (m : ℕ) × Fin (m + 1) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv p := by
    rcases p with ⟨m, ⟨k, hk⟩⟩
    have hm : k + (m - k) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk)
    exact Sigma.ext hm ((Fin.heq_ext_iff (congrArg (· + 1) hm)).mpr rfl)
  right_inv q := by rcases q with ⟨k, n⟩; exact Prod.ext rfl (Nat.add_sub_cancel_left k n)

private lemma summable_rogers_expanded_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    Summable fun nm : ℕ × ℕ ↦
      ∑ p ∈ Finset.range (nm.1 + nm.2 + 1),
        ‖QAnalogue.qBinom q (nm.1 + nm.2) p * u ^ (p.choose 2) *
          x ^ (nm.1 + nm.2 - p) * y ^ p *
          (v ^ (nm.1.choose 2) * w ^ (nm.2.choose 2) * t ^ nm.1 * s ^ nm.2 /
            (TauCeti.qPochhammer q q nm.1 * TauCeti.qPochhammer q q nm.2))‖ := by
  have hv : ‖v‖ ≤ 1 := hvtx.elim le_of_lt And.left
  have hw : ‖w‖ ≤ 1 := hwsx.elim le_of_lt And.left
  let c₁ : ℕ → ℝ := fun a ↦ ‖u * v‖ ^ (a.choose 2) * ‖t * y‖ ^ a
  let c₂ : ℕ → ℝ := fun i ↦ ‖v‖ ^ (i.choose 2) * ‖t * x‖ ^ i
  let c₃ : ℕ → ℝ := fun b ↦ ‖u * w‖ ^ (b.choose 2) * ‖s * y‖ ^ b
  let c₄ : ℕ → ℝ := fun j ↦ ‖w‖ ^ (j.choose 2) * ‖s * x‖ ^ j
  have hs₁ := summable_norm_choose_two_mul_pow_real (norm_nonneg _) (norm_nonneg _) huvty
  have hs₂ := summable_norm_choose_two_mul_pow_real (norm_nonneg _) (norm_nonneg _) hvtx
  have hs₃ := summable_norm_choose_two_mul_pow_real (norm_nonneg _) (norm_nonneg _) huwsy
  have hs₄ := summable_norm_choose_two_mul_pow_real (norm_nonneg _) (norm_nonneg _) hwsx
  have hA : Summable fun n : ℕ ↦ ∑ a ∈ Finset.range (n + 1), c₁ a * c₂ (n - a) :=
    (hasSum_sum_range_mul_of_summable_norm
      (hs₁.congr fun a ↦ (Real.norm_of_nonneg (by positivity : 0 ≤ c₁ a)).symm)
      (hs₂.congr fun i ↦ (Real.norm_of_nonneg (by positivity : 0 ≤ c₂ i)).symm)).summable
  have hD : Summable fun m : ℕ ↦ ∑ b ∈ Finset.range (m + 1), c₃ b * c₄ (m - b) :=
    (hasSum_sum_range_mul_of_summable_norm
      (hs₃.congr fun b ↦ (Real.norm_of_nonneg (by positivity : 0 ≤ c₃ b)).symm)
      (hs₄.congr fun j ↦ (Real.norm_of_nonneg (by positivity : 0 ≤ c₄ j)).symm)).summable
  let B : ℝ := 2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let K : ℝ := 2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hB0 : 0 ≤ B := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hprod : Summable fun nm : ℕ × ℕ ↦
      (B * K * K) * ((∑ a ∈ Finset.range (nm.1 + 1), c₁ a * c₂ (nm.1 - a)) *
        (∑ b ∈ Finset.range (nm.2 + 1), c₃ b * c₄ (nm.2 - b))) :=
    (hA.mul_of_nonneg hD (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).mul_left (B * K * K)
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun ⟨n, m⟩ ↦ ?_) hprod
  let φ : ℕ → ℕ × ℕ := fun p ↦ (min p n, p - min p n)
  let g : ℕ × ℕ → ℝ := fun ab ↦
    (B * K * K) * ((c₁ ab.1 * c₂ (n - ab.1)) * (c₃ ab.2 * c₄ (m - ab.2)))
  have hφ_inj : Set.InjOn φ (Finset.range (n + m + 1) : Set ℕ) := fun p₁ _ p₂ _ hp ↦ by
    have h1 : (φ p₁).1 + (φ p₁).2 = p₁ := Nat.add_sub_of_le (Nat.min_le_left p₁ n)
    have h2 : (φ p₂).1 + (φ p₂).2 = p₂ := Nat.add_sub_of_le (Nat.min_le_left p₂ n)
    rw [← h1, ← h2, hp]
  have hφ_sub : (Finset.range (n + m + 1)).image φ ⊆
      Finset.range (n + 1) ×ˢ Finset.range (m + 1) := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨p, hp, rfl⟩
    rw [Finset.mem_range] at hp
    have hb : p - min p n ≤ m := by
      rcases le_total p n with h | h
      · rw [min_eq_left h, Nat.sub_self]; exact Nat.zero_le m
      · rw [min_eq_right h]; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.min_le_right p n)),
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hb)⟩
  have hterm : ∀ p ∈ Finset.range (n + m + 1),
      ‖QAnalogue.qBinom q (n + m) p * u ^ (p.choose 2) * x ^ (n + m - p) * y ^ p *
        (v ^ (n.choose 2) * w ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))‖ ≤ g (φ p) := fun p hp ↦ by
    have hpnm : p ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    let a : ℕ := min p n
    let b : ℕ := p - a
    have ha_le : a ≤ n := Nat.min_le_right p n
    have hb_le : b ≤ m := by dsimp only [b, a]; omega
    have hab_eq : a + b = p := Nat.add_sub_of_le (Nat.min_le_left p n)
    have hrem : n + m - p = (n - a) + (m - b) := by omega
    have hch_ab := choose_two_add a b; rw [hab_eq] at hch_ab
    have hch_na := choose_two_add a (n - a); rw [Nat.add_sub_cancel' ha_le] at hch_na
    have hch_mb := choose_two_add b (m - b); rw [Nat.add_sub_cancel' hb_le] at hch_mb
    have hu_le : ‖u‖ ^ (p.choose 2) ≤ ‖u‖ ^ (a.choose 2) * ‖u‖ ^ (b.choose 2) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg u) hu (by omega)
    have hv_le : ‖v‖ ^ (n.choose 2) ≤ ‖v‖ ^ (a.choose 2) * ‖v‖ ^ ((n - a).choose 2) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg v) hv (by omega)
    have hw_le : ‖w‖ ^ (m.choose 2) ≤ ‖w‖ ^ (b.choose 2) * ‖w‖ ^ ((m - b).choose 2) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg w) hw (by omega)
    have hpref : ‖QAnalogue.qBinom q (n + m) p‖ *
        (‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer q q m)⁻¹‖) ≤ B * K * K := by
      rw [mul_assoc B K K]
      exact mul_le_mul (QCalculus.norm_qBinom_le hq (n + m) p)
        (mul_le_mul (norm_inv_qPochhammer_self_le hq n) (norm_inv_qPochhammer_self_le hq m)
          (norm_nonneg _) hK0) (by positivity) hB0
    have hpow : ‖u‖ ^ (p.choose 2) * ‖x‖ ^ (n + m - p) * ‖y‖ ^ p *
          (‖v‖ ^ (n.choose 2) * ‖w‖ ^ (m.choose 2) * ‖t‖ ^ n * ‖s‖ ^ m) ≤
        (c₁ a * c₂ (n - a)) * (c₃ b * c₄ (m - b)) := by
      have hmid : (‖u‖ ^ (a.choose 2) * ‖u‖ ^ (b.choose 2)) * ‖x‖ ^ (n + m - p) * ‖y‖ ^ p *
          ((‖v‖ ^ (a.choose 2) * ‖v‖ ^ ((n - a).choose 2)) *
            (‖w‖ ^ (b.choose 2) * ‖w‖ ^ ((m - b).choose 2)) * ‖t‖ ^ n * ‖s‖ ^ m) =
          (c₁ a * c₂ (n - a)) * (c₃ b * c₄ (m - b)) := by
        dsimp only [c₁, c₂, c₃, c₄]
        rw [hrem, pow_add ‖x‖, ← hab_eq, pow_add ‖y‖,
          show ‖t‖ ^ n = ‖t‖ ^ a * ‖t‖ ^ (n - a) by rw [← pow_add, Nat.add_sub_cancel' ha_le],
          show ‖s‖ ^ m = ‖s‖ ^ b * ‖s‖ ^ (m - b) by rw [← pow_add, Nat.add_sub_cancel' hb_le],
          norm_mul u v, norm_mul u w, norm_mul t y, norm_mul t x, norm_mul s y, norm_mul s x,
          mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        ring
      calc ‖u‖ ^ (p.choose 2) * ‖x‖ ^ (n + m - p) * ‖y‖ ^ p *
            (‖v‖ ^ (n.choose 2) * ‖w‖ ^ (m.choose 2) * ‖t‖ ^ n * ‖s‖ ^ m)
          ≤ _ := by gcongr
        _ = (c₁ a * c₂ (n - a)) * (c₃ b * c₄ (m - b)) := hmid
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul (TauCeti.qPochhammer q q n),
      div_eq_mul_inv, mul_inv, ← norm_inv, ← norm_inv, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_pow, norm_pow, norm_pow, norm_pow, norm_pow]
    calc ‖QAnalogue.qBinom q (n + m) p‖ * ‖u‖ ^ (p.choose 2) * ‖x‖ ^ (n + m - p) * ‖y‖ ^ p *
          (‖v‖ ^ (n.choose 2) * ‖w‖ ^ (m.choose 2) * ‖t‖ ^ n * ‖s‖ ^ m *
            (‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer q q m)⁻¹‖))
        = (‖QAnalogue.qBinom q (n + m) p‖ *
            (‖(TauCeti.qPochhammer q q n)⁻¹‖ * ‖(TauCeti.qPochhammer q q m)⁻¹‖)) *
          (‖u‖ ^ (p.choose 2) * ‖x‖ ^ (n + m - p) * ‖y‖ ^ p *
            (‖v‖ ^ (n.choose 2) * ‖w‖ ^ (m.choose 2) * ‖t‖ ^ n * ‖s‖ ^ m)) := by ring
      _ ≤ g (φ p) := mul_le_mul hpref hpow (by positivity) (by positivity)
  calc _ ≤ ∑ p ∈ Finset.range (n + m + 1), g (φ p) := Finset.sum_le_sum hterm
    _ = ∑ ab ∈ (Finset.range (n + m + 1)).image φ, g ab :=
        (Finset.sum_image (f := g) hφ_inj).symm
    _ ≤ ∑ ab ∈ Finset.range (n + 1) ×ˢ Finset.range (m + 1), g ab :=
        Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ ↦ by dsimp [g]; positivity
    _ = (B * K * K) * ((∑ a ∈ Finset.range (n + 1), c₁ a * c₂ (n - a)) *
          (∑ b ∈ Finset.range (m + 1), c₃ b * c₄ (m - b))) := by
        simp only [g, ← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]

private lemma qPochhammer_half_ge_quarter (m : ℕ) :
    (1 / 4 : ℝ) ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m := by
  have hsucc : ∀ k : ℕ, (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) ^ k) ≤
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (k + 1) := by
    intro k
    induction k with
    | zero => simp [TauCeti.qPochhammer_one]; norm_num
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ (1 / 2 : ℝ) (1 / 2) (k + 1),
        ← pow_succ' (1 / 2 : ℝ) (k + 1), pow_succ (1 / 2 : ℝ) (k + 1), pow_succ (1 / 2 : ℝ) k]
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
  cases m with
  | zero => simp; norm_num
  | succ k =>
    have hk := hsucc k
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    nlinarith

private lemma qPochhammer_quarter_ge_half (m : ℕ) :
    (1 / 2 : ℝ) ≤ TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) m := by
  have h : ∀ k : ℕ, (1 / 2 : ℝ) * (1 + (1 / 4 : ℝ) ^ k) ≤
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k := by
    intro k
    induction k with
    | zero => simp; norm_num
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ (1 / 4 : ℝ) (1 / 4) k, ← pow_succ' (1 / 4 : ℝ) k,
        pow_succ (1 / 4 : ℝ) k]
      have h0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have h1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
  have hk := h m
  have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
  nlinarith

private lemma phi01_zero_half_term_eq (z : ℝ) (m : ℕ) :
    QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) z m =
      ((1 / 2 : ℝ) ^ (m * (m - 1)) / TauCeti.qPochhammer (1 / 2) (1 / 2) m) * z ^ m := by
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  have hsq : ((-1 : ℝ) ^ m * (1 / 2) ^ (m.choose 2)) ^ (2 : ℤ) =
      (1 / 2 : ℝ) ^ (m * (m - 1)) := by
    rw [zpow_two, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      ← pow_add, ← two_mul, two_mul_choose_two_eq]
  rw [show ((1 : ℤ) + (1 : ℕ) - (0 : ℕ)) = (2 : ℤ) from rfl, hsq]
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one]
  ring

private lemma phi01_zero_half_ge_two : (2 : ℝ) ≤ QCalculus.phi01 (0 : ℝ) (1 / 2) (1 / 2) := by
  have hs := QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 1) (by omega)
    ![] (b := ![0]) (q := (1 / 2 : ℝ)) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    (fun j _ ↦ by simp) (1 / 2 : ℝ)
  have hnn : ∀ m : ℕ, 0 ≤ QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) (1 / 2) m := fun m ↦ by
    rw [phi01_zero_half_term_eq]
    have hpos := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) m
    positivity
  have hle := hs.sum_le_tsum (Finset.range 2) fun m _ ↦ hnn m
  have hval : (∑ m ∈ Finset.range 2,
      QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) (1 / 2) m) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [phi01_zero_half_term_eq, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]
    norm_num
  rw [QCalculus.phi01_def, QCalculus.basicHypergeom_def]; linarith

private lemma phi01_zero_half_neg_lt_two :
    QCalculus.phi01 (0 : ℝ) (1 / 2) (-(1 / 2)) < 2 := by
  have hs := QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 1) (by omega)
    ![] (b := ![0]) (q := (1 / 2 : ℝ)) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    (fun j _ ↦ by simp) (-(1 / 2 : ℝ))
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hs_maj : Summable fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)
  have hbd : ∀ n : ℕ,
      ‖QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) (-(1 / 2)) (n + 2)‖ ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hpos := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (n + 2)
    have hge := qPochhammer_half_ge_quarter (n + 2)
    have hpow2 : (1 / 2 : ℝ) ^ ((n + 2) * (n + 1)) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    rw [phi01_zero_half_term_eq, show n + 2 - 1 = n + 1 by omega, norm_mul, norm_div,
      Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity), norm_pow, norm_neg,
      Real.norm_of_nonneg (by norm_num), pow_add (1 / 2 : ℝ) n 2]
    have hfrac : (1 / 2 : ℝ) ^ ((n + 2) * (n + 1)) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) (n + 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    calc _ ≤ 1 * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hs_maj
  have htail : ∑' n : ℕ,
      QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) (-(1 / 2)) (n + 2) ≤ 1 / 2 :=
    (Real.le_norm_self _).trans ((norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum hbd hs_maj).trans_eq (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)))
  have ht0 : QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) (-(1 / 2)) 0 = 1 := by simp
  have ht1 : QCalculus.basicHypergeomTerm ![] ![0] (1 / 2 : ℝ) (-(1 / 2)) 1 = -1 := by
    simp only [phi01_zero_half_term_eq, TauCeti.qPochhammer_one]; norm_num
  rw [QCalculus.phi01_def, QCalculus.basicHypergeom_def, hs.tsum_eq_zero_add,
    hs1.tsum_eq_zero_add, ht0, zero_add, ht1]
  linarith

private lemma quarter_cpow_half' : (1 / 4 : ℂ) ^ (1 / 2 : ℂ) = 1 / 2 := by
  have hr : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4), hr]

private lemma phi13_quarter_term_eq (z : ℝ) (n : ℕ) :
    QCalculus.basicHypergeomTerm ![0] ![0, 0, -(1 / 2 : ℂ)] (1 / 2) (z : ℂ) n =
      (((1 / 2 : ℝ) ^ (3 * n.choose 2) / TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n *
          (-z) ^ n : ℝ) : ℂ) := by
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, TauCeti.qPochhammer_zero_left, mul_one, one_mul]
  have hden : TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n *
      TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n =
      ((TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n : ℝ) : ℂ) := by
    rw [← QCalculus.qPochhammer_sq_sq (1 / 2 : ℂ) (1 / 2) n]
    norm_num [TauCeti.qPochhammer_def]
  rw [show ((1 : ℤ) + (3 : ℕ) - (1 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    mul_pow ((-1 : ℂ) ^ n), neg_one_pow_three, ← pow_mul, mul_comm (n.choose 2) 3, one_div,
    hden, neg_pow z n]
  push_cast
  ring

private lemma phi13_quarter_summable (z : ℝ) :
    Summable fun n : ℕ ↦
      QCalculus.basicHypergeomTerm ![0] ![0, 0, -(1 / 2 : ℂ)] (1 / 2) (z : ℂ) n :=
  QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 3) (by omega) ![0]
    (b := ![0, 0, -(1 / 2 : ℂ)]) (by norm_num) (fun j k ↦ by
      fin_cases j
      · simp
      · simp
      · dsimp; intro h
        have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hn : ‖-(1 / 2 : ℂ) * (1 / 2) ^ k‖ < 1 := by
          rw [norm_mul, norm_neg, norm_pow]; norm_num; linarith
        rw [h, norm_one] at hn; exact lt_irrefl 1 hn)
    (z : ℂ)

private lemma phi13_quarter_real_summable (z : ℝ) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (3 * n.choose 2) /
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n * (-z) ^ n :=
  (Complex.reCLM.summable (phi13_quarter_summable z)).congr fun n ↦ by
    rw [Complex.reCLM_apply, phi13_quarter_term_eq z n, Complex.ofReal_re]

private lemma phi13_quarter_re_eq (z : ℝ) :
    (QCalculus.basicHypergeom ![0] ![0, 0, -(1 / 2 : ℂ)] (1 / 2) (z : ℂ)).re =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (3 * n.choose 2) /
        TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n * (-z) ^ n := by
  rw [QCalculus.basicHypergeom_def, Complex.re_tsum (phi13_quarter_summable z)]
  exact tsum_congr fun n ↦ by rw [phi13_quarter_term_eq z n, Complex.ofReal_re]

end PrivateHelpers

section RogersTheorem

/-- Absolute summability over `ℕ × ℕ` of the left-hand series in `theo_rogers`
(`cimart.tex:1721-1734`). -/
theorem summable_rogers_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    Summable fun nm : ℕ × ℕ ↦
      deformedHomogPoly x y u q (nm.1 + nm.2) *
        (v ^ (nm.1.choose 2) * w ^ (nm.2.choose 2) * t ^ nm.1 * s ^ nm.2 /
          (TauCeti.qPochhammer q q nm.1 * TauCeti.qPochhammer q q nm.2)) := by
  refine Summable.of_norm_bounded
    (summable_rogers_expanded_prod hq hvtx hwsx hu huvty huwsy) fun ⟨n, m⟩ ↦ ?_
  rw [deformedHomogPoly_def, Finset.sum_mul]
  exact norm_sum_le _ _

/-- Absolute summability over `ℕ × ℕ` of the right-hand series in `theo_rogers`
(`cimart.tex:1721-1734`). -/
theorem summable_rogers_rhs_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    Summable fun kn : ℕ × ℕ ↦
      (u * v) ^ (kn.1.choose 2) * (u * w) ^ (kn.2.choose 2) *
        ((t * y) ^ kn.1 / TauCeti.qPochhammer q q kn.1) *
        ((u ^ kn.1 * s * y) ^ kn.2 / TauCeti.qPochhammer q q kn.2) *
        QCalculus.deformedQExp q v (t * v ^ kn.1 * x) *
        QCalculus.deformedQExp q w (s * q ^ kn.1 * w ^ kn.2 * x) :=
  summable_deformedQExpOp_mul_deformedQExp hq hvtx hwsx hu huvty huwsy

private noncomputable def rogersLhsTerm {𝕜 : Type*} [NormedField 𝕜]
    (q u v w t s x y : 𝕜) (n m : ℕ) : 𝕜 :=
  deformedHomogPoly x y u q (n + m) *
    (v ^ (n.choose 2) * w ^ (m.choose 2) * t ^ n * s ^ m /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))

private noncomputable def rogersMidTerm {𝕜 : Type*} [NormedField 𝕜]
    (q u v w t s x y : 𝕜) (k j : ℕ) : 𝕜 :=
  QAnalogue.qBinom q (k + j) k * u ^ (k.choose 2) * x ^ j * y ^ k *
    (∑ n ∈ Finset.range (k + j + 1),
      v ^ (n.choose 2) * w ^ ((k + j - n).choose 2) * t ^ n * s ^ (k + j - n) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k + j - n)))

private lemma rogers_diag_re_index {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    (∑' n : ℕ, ∑' m : ℕ,
      deformedHomogPoly x y u q (n + m) *
        (v ^ (n.choose 2) * w ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' k : ℕ, ∑' j : ℕ,
        QAnalogue.qBinom q (k + j) k * u ^ (k.choose 2) * x ^ j * y ^ k *
          (∑ n ∈ Finset.range (k + j + 1),
            v ^ (n.choose 2) * w ^ ((k + j - n).choose 2) * t ^ n * s ^ (k + j - n) /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k + j - n))) := by
  have hs_L : Summable (Function.uncurry (rogersLhsTerm q u v w t s x y)) :=
    (summable_rogers_prod (x := x) (y := y) hq hvtx hwsx hu huvty huwsy).congr
      fun ⟨_, _⟩ ↦ rfl
  let E : ℕ → ℕ → ℝ := fun n m ↦
    ∑ p ∈ Finset.range (n + m + 1),
      ‖QAnalogue.qBinom q (n + m) p * u ^ (p.choose 2) * x ^ (n + m - p) * y ^ p *
        (v ^ (n.choose 2) * w ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))‖
  have hs_E : Summable (Function.uncurry E) :=
    (summable_rogers_expanded_prod (x := x) (y := y) hq hvtx hwsx hu huvty huwsy).congr
      fun ⟨_, _⟩ ↦ rfl
  have hs_diag := summable_diag_of_summable_prod (F := E) hs_E
  have hs_sig : Summable fun p : (r : ℕ) × Fin (r + 1) ↦
      ‖rogersMidTerm q u v w t s x y p.2.1 (p.1 - p.2.1)‖ := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_) hs_diag
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range
      (fun k ↦ ‖rogersMidTerm q u v w t s x y k (r - k)‖) (r + 1)]
    have hrhs : (∑ n ∈ Finset.range (r + 1), E n (r - n)) =
        ∑ k ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1),
          ‖QAnalogue.qBinom q r k * u ^ (k.choose 2) * x ^ (r - k) * y ^ k *
            (v ^ (n.choose 2) * w ^ ((r - n).choose 2) * t ^ n * s ^ (r - n) /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (r - n)))‖ := by
      have h1 : (∑ n ∈ Finset.range (r + 1), E n (r - n)) =
          ∑ n ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r + 1),
            ‖QAnalogue.qBinom q r k * u ^ (k.choose 2) * x ^ (r - k) * y ^ k *
              (v ^ (n.choose 2) * w ^ ((r - n).choose 2) * t ^ n * s ^ (r - n) /
                (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (r - n)))‖ :=
        Finset.sum_congr rfl fun n hn ↦ by
          dsimp only [E]
          rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
      exact h1.trans Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [rogersMidTerm, Nat.add_sub_cancel' hkr, Finset.mul_sum]
    exact norm_sum_le _ _
  have hs_M : Summable (Function.uncurry (rogersMidTerm q u v w t s x y)) := by
    have hs_M_norm : Summable fun nm : ℕ × ℕ ↦ ‖rogersMidTerm q u v w t s x y nm.1 nm.2‖ :=
      (antidiagonalSigmaEquiv'.summable_iff
        (f := fun nm : ℕ × ℕ ↦ ‖rogersMidTerm q u v w t s x y nm.1 nm.2‖)).mp
        (hs_sig.congr fun ⟨_, _⟩ ↦ rfl)
    exact (hs_M_norm.congr fun ⟨_, _⟩ ↦ rfl).of_norm
  change (∑' n : ℕ, ∑' m : ℕ, rogersLhsTerm q u v w t s x y n m) =
    ∑' k : ℕ, ∑' j : ℕ, rogersMidTerm q u v w t s x y k j
  rw [← tsum_diag_eq_tsum_tsum (F := rogersLhsTerm q u v w t s x y) hs_L,
    ← tsum_diag_eq_tsum_tsum (F := rogersMidTerm q u v w t s x y) hs_M]
  refine tsum_congr fun r ↦ ?_
  have hlhs : (∑ n ∈ Finset.range (r + 1), rogersLhsTerm q u v w t s x y n (r - n)) =
      deformedHomogPoly x y u q r *
        (∑ n ∈ Finset.range (r + 1),
          v ^ (n.choose 2) * w ^ ((r - n).choose 2) * t ^ n * s ^ (r - n) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (r - n))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [rogersLhsTerm, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  have hmid : (∑ k ∈ Finset.range (r + 1), rogersMidTerm q u v w t s x y k (r - k)) =
      deformedHomogPoly x y u q r *
        (∑ n ∈ Finset.range (r + 1),
          v ^ (n.choose 2) * w ^ ((r - n).choose 2) * t ^ n * s ^ (r - n) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (r - n))) := by
    rw [deformedHomogPoly_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [rogersMidTerm, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  exact hlhs.trans hmid.symm

private lemma rogers_op_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) :
    (∑' k : ℕ, ∑' j : ℕ,
      QAnalogue.qBinom q (k + j) k * u ^ (k.choose 2) * x ^ j * y ^ k *
        (∑ n ∈ Finset.range (k + j + 1),
          v ^ (n.choose 2) * w ^ ((k + j - n).choose 2) * t ^ n * s ^ (k + j - n) /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k + j - n)))) =
      deformedQExpOp q u y
        (fun X ↦ QCalculus.deformedQExp q v (t * X) * QCalculus.deformedQExp q w (s * X)) x := by
  let c : ℕ → 𝕜 := fun r ↦ ∑ n ∈ Finset.range (r + 1),
    v ^ (n.choose 2) * w ^ ((r - n).choose 2) * t ^ n * s ^ (r - n) /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (r - n))
  obtain ⟨r₁, hr₁, hxr₁, hdom₁⟩ := deformedQExp_radius_pos_and_bound hvtx
  obtain ⟨r₂, hr₂, hxr₂, hdom₂⟩ := deformedQExp_radius_pos_and_bound hwsx
  let R : ℝ := min r₁ r₂
  have hR : 0 < R := lt_min hr₁ hr₂
  have hxR : ‖x‖ < R := lt_min hxr₁ hxr₂
  let a₁ : ℕ → 𝕜 := fun n ↦ v ^ (n.choose 2) * t ^ n / TauCeti.qPochhammer q q n
  let a₂ : ℕ → 𝕜 := fun m ↦ w ^ (m.choose 2) * s ^ m / TauCeti.qPochhammer q q m
  have ha₁ : ∀ X : 𝕜, ‖X‖ < R → Summable fun n : ℕ ↦ ‖a₁ n * X ^ n‖ := fun X hX ↦
    (QCalculus.summable_norm_deformedQExpTerm hq
      (hdom₁ X (hX.trans_le (min_le_left _ _)))).congr fun n ↦ by
        simp only [QCalculus.deformedQExpTerm_def, a₁, mul_pow, norm_mul, norm_div, norm_pow]; ring
  have ha₂ : ∀ X : 𝕜, ‖X‖ < R → Summable fun m : ℕ ↦ ‖a₂ m * X ^ m‖ := fun X hX ↦
    (QCalculus.summable_norm_deformedQExpTerm hq
      (hdom₂ X (hX.trans_le (min_le_right _ _)))).congr fun m ↦ by
        simp only [QCalculus.deformedQExpTerm_def, a₂, mul_pow, norm_mul, norm_div, norm_pow]; ring
  have hsplit_c : ∀ (X : 𝕜) (r : ℕ), c r * X ^ r =
      ∑ n ∈ Finset.range (r + 1), (a₁ n * X ^ n) * (a₂ (r - n) * X ^ (r - n)) := fun X r ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have hnr : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp only [a₁, a₂]
      rw [show X ^ r = X ^ n * X ^ (r - n) by rw [← pow_add, Nat.add_sub_of_le hnr]]; ring
  have hsum_c : ∀ X : 𝕜, ‖X‖ < R → Summable fun r : ℕ ↦ ‖c r‖ * ‖X‖ ^ r := fun X hX ↦ by
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (f := fun n ↦ ‖a₁ n * X ^ n‖) (g := fun m ↦ ‖a₂ m * X ^ m‖)
      ((ha₁ X hX).congr fun n ↦ (norm_norm _).symm)
      ((ha₂ X hX).congr fun m ↦ (norm_norm _).symm)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hcauchy.summable
    rw [← norm_pow, ← norm_mul, hsplit_c X r]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ (norm_mul _ _).le)
  have hg_c : ∀ X : 𝕜, ‖X‖ < R →
      QCalculus.deformedQExp q v (t * X) * QCalculus.deformedQExp q w (s * X) =
        ∑' r : ℕ, c r * X ^ r := fun X hX ↦ by
    have hcauchy := hasSum_sum_range_mul_of_summable_norm (ha₁ X hX) (ha₂ X hX)
    have hf₁ : QCalculus.deformedQExp q v (t * X) = ∑' n : ℕ, a₁ n * X ^ n := by
      rw [QCalculus.deformedQExp_eq_tsum]
      exact tsum_congr fun n ↦ by rw [QCalculus.deformedQExpTerm_def, mul_pow]; dsimp [a₁]; ring
    have hf₂ : QCalculus.deformedQExp q w (s * X) = ∑' m : ℕ, a₂ m * X ^ m := by
      rw [QCalculus.deformedQExp_eq_tsum]
      exact tsum_congr fun m ↦ by rw [QCalculus.deformedQExpTerm_def, mul_pow]; dsimp [a₂]; ring
    rw [hf₁, hf₂, ← hcauchy.tsum_eq]
    exact tsum_congr fun r ↦ (hsplit_c X r).symm
  rw [deformedQExpOp_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [(QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hR hsum_c hg_c k).2 x hxR,
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [Nat.add_comm k j]
  change QAnalogue.qBinom q (j + k) k * u ^ (k.choose 2) * x ^ j * y ^ k * c (j + k) = _
  calc QAnalogue.qBinom q (j + k) k * u ^ (k.choose 2) * x ^ j * y ^ k * c (j + k)
      = ((TauCeti.qPochhammer q q k)⁻¹ * TauCeti.qPochhammer q q k) *
          (QAnalogue.qBinom q (j + k) k * u ^ (k.choose 2) * x ^ j * y ^ k * c (j + k)) := by
        rw [inv_mul_cancel₀ hqk, one_mul]
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Rogers formula (`cimart.tex:1721-1734`, `theo_rogers`): bilinear generating identity for
$\mathrm{R}_{n + m}(x, y; u \mid q)$. -/
theorem theo_rogers {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    (∑' n : ℕ, ∑' m : ℕ,
      deformedHomogPoly x y u q (n + m) *
        (v ^ (n.choose 2) * w ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' k : ℕ, ∑' n : ℕ,
        (u * v) ^ (k.choose 2) * (u * w) ^ (n.choose 2) *
          ((t * y) ^ k / TauCeti.qPochhammer q q k) *
          ((u ^ k * s * y) ^ n / TauCeti.qPochhammer q q n) *
          QCalculus.deformedQExp q v (t * v ^ k * x) *
          QCalculus.deformedQExp q w (s * q ^ k * w ^ n * x) :=
  (rogers_diag_re_index hq hvtx hwsx hu huvty huwsy).trans
    ((rogers_op_eq hq hvtx hwsx).trans
      (deformedQExpOp_mul_deformedQExp hq hvtx hwsx hu huvty huwsy))

/-- `HasSum` over `ℕ × ℕ` for the left-hand series in `theo_rogers` (`cimart.tex:1721-1734`). -/
theorem hasSum_rogers_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    HasSum (fun nm : ℕ × ℕ ↦
      deformedHomogPoly x y u q (nm.1 + nm.2) *
        (v ^ (nm.1.choose 2) * w ^ (nm.2.choose 2) * t ^ nm.1 * s ^ nm.2 /
          (TauCeti.qPochhammer q q nm.1 * TauCeti.qPochhammer q q nm.2)))
      (∑' k : ℕ, ∑' n : ℕ,
        (u * v) ^ (k.choose 2) * (u * w) ^ (n.choose 2) *
          ((t * y) ^ k / TauCeti.qPochhammer q q k) *
          ((u ^ k * s * y) ^ n / TauCeti.qPochhammer q q n) *
          QCalculus.deformedQExp q v (t * v ^ k * x) *
          QCalculus.deformedQExp q w (s * q ^ k * w ^ n * x)) := by
  have hs := summable_rogers_prod (x := x) (y := y) hq hvtx hwsx hu huvty huwsy
  rw [← theo_rogers hq hvtx hwsx hu huvty huwsy, ← hs.tsum_prod]
  exact hs.hasSum

/-- `HasSum` over `ℕ × ℕ` for the right-hand series in `theo_rogers` (`cimart.tex:1721-1734`). -/
theorem hasSum_rogers_rhs_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u v w t s x y : 𝕜} (hq : ‖q‖ < 1)
    (hvtx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * x‖ < 1))
    (hwsx : ‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ ‖s * x‖ < 1)) (hu : ‖u‖ ≤ 1)
    (huvty : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (huwsy : ‖u * w‖ < 1 ∨ (‖u * w‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    HasSum (fun kn : ℕ × ℕ ↦
      (u * v) ^ (kn.1.choose 2) * (u * w) ^ (kn.2.choose 2) *
        ((t * y) ^ kn.1 / TauCeti.qPochhammer q q kn.1) *
        ((u ^ kn.1 * s * y) ^ kn.2 / TauCeti.qPochhammer q q kn.2) *
        QCalculus.deformedQExp q v (t * v ^ kn.1 * x) *
        QCalculus.deformedQExp q w (s * q ^ kn.1 * w ^ kn.2 * x))
      (∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x y u q (n + m) *
          (v ^ (n.choose 2) * w ^ (m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) := by
  have hs := summable_rogers_rhs_prod (x := x) (y := y) hq hvtx hwsx hu huvty huwsy
  rw [theo_rogers hq hvtx hwsx hu huvty huwsy, ← hs.tsum_prod]
  exact hs.hasSum

end RogersTheorem

section Corollary9AndSpecializations

/-- Corollary 9 (`cimart.tex:1736-1742`, `coro9`): $v = w = 1$ specialization of `theo_rogers`. -/
theorem coro9 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ‖s * x‖ < 1)
    (huty : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (husy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖s * y‖ < 1)) :
    (∑' n : ℕ, ∑' m : ℕ,
      deformedHomogPoly x y u q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q)⁻¹ *
        ∑' k : ℕ, u ^ (k.choose 2) *
          (TauCeti.qPochhammer (s * x) q k / TauCeti.qPochhammer q q k) *
          (t * y) ^ k * QCalculus.deformedQExp q u (u ^ k * s * y) := by
  have htr := theo_rogers (u := u) (v := (1 : 𝕜)) (w := (1 : 𝕜)) (t := t) (s := s) (x := x)
    (y := y) hq (Or.inr ⟨norm_one.le, htx⟩) (Or.inr ⟨norm_one.le, hsx⟩)
    (huty.elim le_of_lt And.left) (by simpa only [mul_one] using huty)
    (by simpa only [mul_one] using husy)
  simp only [one_pow, one_mul, mul_one] at htr
  rw [htr, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hskx : ‖s * q ^ k * x‖ < 1 := by
    rw [show s * q ^ k * x = s * x * q ^ k by ring]; exact norm_pow_mul_lt_one' hq hsx k
  have hsplit := inv_qPochhammerInf_split_div' hq hsx k
  rw [show s * x * q ^ k = s * q ^ k * x by ring] at hsplit
  rw [QCalculus.deformedQExp_one_mid hq htx, QCalculus.deformedQExp_one_mid hq hskx, hsplit,
    QCalculus.deformedQExp_eq_tsum (u := u), ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.deformedQExpTerm_def, mul_inv]
  ring

/-- Rogers formula for univariate Rogers--Szegő polynomials $\mathrm{h}_n(x \mid q)$
(`cimart.tex:1745-1749`, `coro9` bullet 1). -/
theorem coro9_rogersSzegoUnivar {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x : 𝕜} (hq : ‖q‖ < 1) (hs : ‖s‖ < 1) (ht : ‖t‖ < 1)
    (hxs : ‖x * s‖ < 1) (hxt : ‖x * t‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      rogersSzegoUnivar x q (n + m) *
        ((t ^ n / TauCeti.qPochhammer q q n) * (s ^ m / TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (x * s * t) q /
        (TauCeti.qPochhammerInf t q * TauCeti.qPochhammerInf (x * t) q *
          TauCeti.qPochhammerInf s q * TauCeti.qPochhammerInf (x * s) q) := by
  have hxt' : ‖t * x‖ < 1 := by rwa [mul_comm]
  have hxs' : ‖s * x‖ < 1 := by rwa [mul_comm]
  have hc := coro9 (u := (1 : 𝕜)) (t := t) (s := s) (x := (1 : 𝕜)) (y := x) hq
    (by simpa using ht) (by simpa using hs) (Or.inr ⟨norm_one.le, hxt'⟩)
    (Or.inr ⟨norm_one.le, hxs'⟩)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      rogersSzegoUnivar x q (n + m) *
        ((t ^ n / TauCeti.qPochhammer q q n) * (s ^ m / TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly 1 x 1 q (n + m) *
          (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by
      rw [rogersSzegoUnivar_eq_deformedHomogPoly', div_mul_div_comm]
  rw [hlhs, hc]
  simp only [mul_one, one_pow, one_mul, QCalculus.deformedQExp_one_mid hq hxs']
  rw [tsum_mul_right, QCalculus.tsum_qBinomial s hq hxt', mul_comm s x, mul_comm t x,
    show s * (x * t) = x * s * t by ring]
  have ht_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht
  have hs_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hs
  have hxs_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hxs
  have hxt_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hxt
  field_simp [ht_ne, hs_ne, hxs_ne, hxt_ne]

/-- Rogers formula for homogeneous Rogers--Szegő polynomials $\mathrm{r}_n(x, y \mid q)$
(`cimart.tex:1751-1756`, `coro9` bullet 2). -/
theorem coro9_rogersSzego {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ‖s * x‖ < 1)
    (hsy : ‖s * y‖ < 1) (hty : ‖t * y‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      QCalculus.rogersSzego (n + m) q x y *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (s * t * x * y) q /
        (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q *
          TauCeti.qPochhammerInf (s * y) q * TauCeti.qPochhammerInf (t * y) q) := by
  have hc := coro9 (u := (1 : 𝕜)) (t := t) (s := s) (x := x) (y := y) hq htx hsx
    (Or.inr ⟨norm_one.le, hty⟩) (Or.inr ⟨norm_one.le, hsy⟩)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      QCalculus.rogersSzego (n + m) q x y *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x y 1 q (n + m) *
          (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [deformedHomogPoly_one_mid]
  rw [hlhs, hc]
  simp only [one_pow, one_mul, QCalculus.deformedQExp_one_mid hq hsy]
  rw [tsum_mul_right, QCalculus.tsum_qBinomial (s * x) hq hty,
    show s * x * (t * y) = s * t * x * y by ring]
  have htx_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq htx
  have hsx_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hsx
  have hsy_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hsy
  have hty_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hty
  field_simp [htx_ne, hsx_ne, hsy_ne, hty_ne]

/-- Rogers formula for Cauchy polynomials $\mathrm{P}_n(x, y)$
(`cimart.tex:1758-1769`, `coro9` bullet 3). -/
theorem coro9_cauchyPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ‖s * x‖ < 1)
    (hsy : ∀ j : ℕ, s * y * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      cauchyPoly x y q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (s * y) q /
        (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q)) *
        QCalculus.phi11 (s * x) (s * y) q (t * y) := by
  have hc := coro9 (u := q) (t := t) (s := s) (x := x) (y := -y) hq htx hsx (Or.inl hq) (Or.inl hq)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      cauchyPoly x y q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x (-y) q q (n + m) *
          (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [cauchyPoly_eq_deformedHomogPoly]
  rw [hlhs, hc, QCalculus.phi11_eq_tsum,
    show TauCeti.qPochhammerInf (s * y) q /
        (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q) =
      (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q)⁻¹ *
        TauCeti.qPochhammerInf (s * y) q by ring, mul_assoc]
  congr 1; rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show q ^ k * s * (-y) = -(s * y * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    qPochhammerInf_split_div' hq hsy k, show t * (-y) = -(t * y) by ring, neg_pow (t * y) k]
  ring

/-- Rogers formula for homogeneous Stieltjes--Wigert polynomials $\mathrm{S}_n(x, y; q)$
(`cimart.tex:1771-1776`, `coro9` bullet 4). -/
theorem coro9_homogStieltjesWigert {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ‖s * x‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      homogStieltjesWigert x y q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q)⁻¹ *
        ∑' k : ℕ, q ^ (k ^ 2) *
          (TauCeti.qPochhammer (s * x) q k / TauCeti.qPochhammer q q k) *
          (t * y) ^ k * QCalculus.rogersRamanujanQExp q (q ^ (2 * k) * s * y) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hc := coro9 (u := q ^ 2) (t := t) (s := s) (x := x) (y := q * y) hq htx hsx
    (Or.inl hq2) (Or.inl hq2)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      homogStieltjesWigert x y q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x (q * y) (q ^ 2) q (n + m) *
          (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [homogStieltjesWigert_eq_deformedHomogPoly]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [QCalculus.rogersRamanujanQExp_def, ← pow_mul q 2 (k.choose 2),
    show t * (q * y) = q * (t * y) by ring, mul_pow q (t * y) k, ← pow_mul q 2 k,
    show q ^ (2 * k) * s * (q * y) = q * (q ^ (2 * k) * s * y) by ring,
    show q ^ (2 * k.choose 2) * (TauCeti.qPochhammer (s * x) q k / TauCeti.qPochhammer q q k) *
      (q ^ k * (t * y) ^ k) = (q ^ (2 * k.choose 2) * q ^ k) *
      (TauCeti.qPochhammer (s * x) q k / TauCeti.qPochhammer q q k) * (t * y) ^ k by ring,
    ← pow_add, two_mul_choose_two_add_id]

/-- Rogers formula for Exton polynomials $\mathrm{E}_n(x, y; q)$
(`cimart.tex:1778-1783`, `coro9` bullet 5). -/
theorem coro9_extonPoly {q t s x y : ℂ} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ‖s * x‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      extonPoly x y q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q)⁻¹ *
        ∑' k : ℕ, (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          (TauCeti.qPochhammer (s * x) q k / TauCeti.qPochhammer q q k) *
          (t * y) ^ k * QCalculus.extonQExp q (q ^ ((k : ℂ) / 2) * s * y) := by
  have hsq : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one' hq
  have hc := coro9 (u := q ^ (1 / 2 : ℂ)) (t := t) (s := s) (x := x) (y := y) hq htx hsx
    (Or.inl hsq) (Or.inl hsq)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      extonPoly x y q (n + m) *
        (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q (n + m) *
          (t ^ n * s ^ m / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [extonPoly_eq_deformedHomogPoly']
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [QCalculus.extonQExp_def, ← Complex.cpow_nat_mul q k (1 / 2 : ℂ),
    show (k : ℂ) * (1 / 2 : ℂ) = (k : ℂ) / 2 by ring]

end Corollary9AndSpecializations

section Corollary10AndSpecializations

/-- Corollary 10 (`cimart.tex:1786-1798`, `coro10`): $v = 1$, $w = q$, $s \mapsto -s$
specialization of `theo_rogers`. -/
theorem coro10 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1)
    (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1)
    (huty : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖t * y‖ < 1)) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * deformedHomogPoly x y u q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (s * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, u ^ (k.choose 2) *
          ((t * y) ^ k / (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.deformedBasicHypergeom ![0] ![s * x * q ^ k] q u (u ^ k * s * y) := by
  have hu : ‖u‖ ≤ 1 := huty.elim le_of_lt And.left
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  have htr := theo_rogers (u := u) (v := (1 : 𝕜)) (w := q) (t := t) (s := -s) (x := x) (y := y)
    hq (Or.inr ⟨norm_one.le, htx⟩) (Or.inl hq) hu (by simpa only [mul_one] using huty)
    (Or.inl huq)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * deformedHomogPoly x y u q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x y u q (n + m) *
          ((1 : 𝕜) ^ (n.choose 2) * q ^ (m.choose 2) * t ^ n * (-s) ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [one_pow, one_mul, neg_pow s m]; ring
  rw [hlhs, htr, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsplit_k := qPochhammerInf_split_div' hq hsx k
  rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hsplit_n := qPochhammerInf_split_div' hq
    (fun j h ↦ hsx (k + j) (by rwa [pow_add, ← mul_assoc])) n
  simp only [mul_one, one_pow, QCalculus.deformedQExp_one_mid hq htx]
  rw [show (-s) * q ^ k * q ^ n * x = -(s * x * q ^ k * q ^ n) by ring,
    QCalculus.deformedQExp_self_mid hq, hsplit_n, hsplit_k, deformedPhi11_zero_term',
    show u ^ k * (-s) * y = -(u ^ k * s * y) by ring, neg_pow (u ^ k * s * y) n]
  ring

/-- Corollary 10 bullet 1 (`cimart.tex:1801-1812`, `r_n`): $u = 1$ specialization. -/
theorem coro10_rogersSzego {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1)
    (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) (hty : ‖t * y‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * QCalculus.rogersSzego (n + m) q x y *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (s * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, ((t * y) ^ k / (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.phi11 0 (s * x * q ^ k) q (s * y) := by
  have hc := coro10 (u := (1 : 𝕜)) (t := t) (s := s) (x := x) (y := y) hq htx hsx
    (Or.inr ⟨norm_one.le, hty⟩)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * QCalculus.rogersSzego (n + m) q x y *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : 𝕜) ^ m * deformedHomogPoly x y 1 q (n + m) *
          (q ^ (m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [deformedHomogPoly_one_mid]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [one_pow, one_mul, QCalculus.deformedBasicHypergeom_one_left, QCalculus.phi11_def]

/-- Repaired Corollary 10 bullet 2 (`cimart.tex:1815-1825`, `P_n`) with $(-t y)^k$ and
$+(q^k s y)$. -/
theorem coro10_cauchyPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * cauchyPoly x y q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (s * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, q ^ (k.choose 2) *
          ((-t * y) ^ k / (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.phi01 (s * x * q ^ k) q (q ^ k * s * y) := by
  have hc := coro10 (u := q) (t := t) (s := s) (x := x) (y := -y) hq htx hsx (Or.inl hq)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * cauchyPoly x y q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : 𝕜) ^ m * deformedHomogPoly x (-y) q q (n + m) *
          (q ^ (m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [cauchyPoly_eq_deformedHomogPoly]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [deformedPhi11_zero_self_eq_phi01, show -(q ^ k * s * (-y)) = q ^ k * s * y by ring,
    show t * (-y) = -t * y by ring]

/-- Disproof of the literal signs $+(t y)^k$ and $-(q^k s y)$ in `cimart.tex:1818-1824`
(`coro10` bullet 2, $\mathrm{P}_n$) at $x = 0, y = 1, t = 0, s = 1/2, q = 1/2$. -/
theorem coro10_cauchyPoly_cimart_false :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℝ) ^ m * cauchyPoly 0 1 (1 / 2) (n + m) *
        ((1 / 2 : ℝ) ^ (m.choose 2) * (0 : ℝ) ^ n * (1 / 2) ^ m /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) n * TauCeti.qPochhammer (1 / 2) (1 / 2) m))) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 0) (1 / 2) /
          TauCeti.qPochhammerInf ((0 : ℝ) * 0) (1 / 2)) *
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k.choose 2) *
          (((0 : ℝ) * 1) ^ k /
            (TauCeti.qPochhammer ((1 / 2 : ℝ) * 0) (1 / 2) k *
              TauCeti.qPochhammer (1 / 2) (1 / 2) k)) *
          QCalculus.phi01 ((1 / 2 : ℝ) * 0 * (1 / 2) ^ k) (1 / 2)
            (-((1 / 2 : ℝ) ^ k * (1 / 2) * 1)) := by
  have hrep := coro10_cauchyPoly (𝕜 := ℝ) (q := 1 / 2) (t := 0) (s := 1 / 2) (x := 0) (y := 1)
    (by norm_num) (by norm_num) (fun j ↦ by simp)
  rw [hrep, mul_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, div_self one_ne_zero, one_mul,
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]),
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
  simp only [Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2), pow_zero, TauCeti.qPochhammer_zero,
    mul_one, div_one, one_mul, neg_zero]
  exact ne_of_gt (lt_of_lt_of_le phi01_zero_half_neg_lt_two phi01_zero_half_ge_two)

/-- Corollary 10 bullet 3 (`cimart.tex:1827-1838`, `S_n`): $u = q^2$, $y \mapsto q y$
specialization. -/
theorem coro10_homogStieltjesWigert {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * homogStieltjesWigert x y q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (s * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, q ^ (k ^ 2) *
          ((t * y) ^ k / (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.basicHypergeom ![] ![s * x * q ^ k, 0] q (q ^ (2 * k + 1) * s * y) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hc := coro10 (u := q ^ 2) (t := t) (s := s) (x := x) (y := q * y) hq htx hsx (Or.inl hq2)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ m * homogStieltjesWigert x y q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : 𝕜) ^ m * deformedHomogPoly x (q * y) (q ^ 2) q (n + m) *
          (q ^ (m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [homogStieltjesWigert_eq_deformedHomogPoly]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [deformedPhi11_zero_sq_eq_phi02, ← pow_mul q 2 (k.choose 2),
    show t * (q * y) = q * (t * y) by ring, mul_pow q (t * y) k, ← pow_mul q 2 k,
    show q ^ (2 * k) * s * (q * y) = q ^ (2 * k + 1) * s * y by rw [pow_succ]; ring,
    show q ^ (2 * k.choose 2) * (q ^ k * (t * y) ^ k /
      (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) =
      (q ^ (2 * k.choose 2) * q ^ k) * ((t * y) ^ k /
      (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) by ring,
    ← pow_add, two_mul_choose_two_add_id]

/-- Repaired Corollary 10 bullet 4 (`cimart.tex:1840-1851`, `E_n`) with $+(q^{k / 2} s y)$. -/
theorem coro10_extonPoly {q t s x y : ℂ} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1)
    (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ m * extonPoly x y q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      (TauCeti.qPochhammerInf (s * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          ((t * y) ^ k / (TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.basicHypergeom ![0]
            ![(s * x * q ^ k) ^ (1 / 2 : ℂ), -((s * x * q ^ k) ^ (1 / 2 : ℂ)),
              -(q ^ (1 / 2 : ℂ))]
            (q ^ (1 / 2 : ℂ)) (q ^ ((k : ℂ) / 2) * s * y) := by
  have hsq : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one' hq
  have hc := coro10 (u := q ^ (1 / 2 : ℂ)) (t := t) (s := s) (x := x) (y := y) hq htx hsx
    (Or.inl hsq)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ m * extonPoly x y q (n + m) *
        (q ^ (m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : ℂ) ^ m * deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q (n + m) *
          (q ^ (m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [extonPoly_eq_deformedHomogPoly']
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [deformedPhi11_zero_sq_eq_phi13 (cpow_half_sq' q) (cpow_half_sq' (s * x * q ^ k)),
    ← Complex.cpow_nat_mul q k (1 / 2 : ℂ), show (k : ℂ) * (1 / 2 : ℂ) = (k : ℂ) / 2 by ring]

/-- Disproof of the literal sign $-(q^{k / 2} s y)$ in `cimart.tex:1849` (`coro10` bullet 4,
$\mathrm{E}_n$) at $x = 0, y = 1, t = 0, s = 1/2, q = 1/4$. -/
theorem coro10_extonPoly_cimart_false :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ m * extonPoly 0 1 (1 / 4) (n + m) *
        ((1 / 4 : ℂ) ^ (m.choose 2) * (0 : ℂ) ^ n * (1 / 2) ^ m /
          (TauCeti.qPochhammer (1 / 4) (1 / 4) n * TauCeti.qPochhammer (1 / 4) (1 / 4) m))) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 0) (1 / 4) /
          TauCeti.qPochhammerInf ((0 : ℂ) * 0) (1 / 4)) *
        ∑' k : ℕ, ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          (((0 : ℂ) * 1) ^ k /
            (TauCeti.qPochhammer ((1 / 2 : ℂ) * 0) (1 / 4) k *
              TauCeti.qPochhammer (1 / 4) (1 / 4) k)) *
          QCalculus.basicHypergeom ![0]
            ![((1 / 2 : ℂ) * 0 * (1 / 4) ^ k) ^ (1 / 2 : ℂ),
              -(((1 / 2 : ℂ) * 0 * (1 / 4) ^ k) ^ (1 / 2 : ℂ)),
              -((1 / 4 : ℂ) ^ (1 / 2 : ℂ))]
            ((1 / 4 : ℂ) ^ (1 / 2 : ℂ))
            (-((1 / 4 : ℂ) ^ ((k : ℂ) / 2) * (1 / 2) * 1)) := by
  have hrep := coro10_extonPoly (q := (1 / 4 : ℂ)) (t := 0) (s := 1 / 2) (x := 0) (y := 1)
    (by norm_num) (by norm_num) (fun j ↦ by simp)
  rw [hrep, mul_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, div_self one_ne_zero, one_mul,
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]),
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]), quarter_cpow_half']
  simp only [Nat.cast_zero, zero_div, Complex.cpow_zero, one_mul, mul_one,
    Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), neg_zero, pow_zero,
    Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2), TauCeti.qPochhammer_zero, div_one]
  intro heq
  have hre := congrArg Complex.re heq
  have hp := phi13_quarter_re_eq (1 / 2)
  have hn := phi13_quarter_re_eq (-(1 / 2))
  push_cast at hp hn
  rw [hp, hn] at hre
  have hs_pos := phi13_quarter_real_summable (1 / 2)
  have hs_neg := phi13_quarter_real_summable (-(1 / 2))
  have hmaj : Summable fun j : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16)
  have hbd : ∀ j : ℕ,
      ‖(1 / 2 : ℝ) ^ (3 * (j + 2).choose 2) /
          TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) (j + 2) * (-(1 / 2 : ℝ)) ^ (j + 2)‖ ≤
        (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    have hpos := TauCeti.qPochhammer_pos (a := (1 / 4 : ℝ)) (q := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (j + 2)
    have hge := qPochhammer_quarter_ge_half (j + 2)
    have hch : 3 ≤ 3 * (j + 2).choose 2 := by
      have : 1 ≤ (j + 2).choose 2 := by
        rw [Nat.choose_two_right, show j + 2 - 1 = j + 1 by omega]
        exact Nat.div_pos (by nlinarith) (by norm_num)
      omega
    have hp3 : (1 / 2 : ℝ) ^ (3 * (j + 2).choose 2) ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hch
    have hfrac : (1 / 2 : ℝ) ^ (3 * (j + 2).choose 2) /
        TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) (j + 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ hpos]; linarith
    rw [norm_mul, norm_div, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos.le,
      norm_pow, norm_neg, Real.norm_of_nonneg (by norm_num), pow_add (1 / 2 : ℝ) j 2]
    calc _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ 2) := by gcongr
      _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
  have htail : ∑' j : ℕ, ((1 / 2 : ℝ) ^ (3 * (j + 2).choose 2) /
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) (j + 2) * (-(1 / 2 : ℝ)) ^ (j + 2)) ≤ 1 / 8 :=
    (Real.le_norm_self _).trans ((norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum hbd hmaj).trans_eq (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)))
  have hLHS_lt : (∑' n : ℕ, (1 / 2 : ℝ) ^ (3 * n.choose 2) /
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n * (-(1 / 2 : ℝ)) ^ n) < 1 := by
    rw [hs_pos.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_pos).tsum_eq_zero_add]
    simp only [Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2),
      Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), mul_zero, pow_zero, pow_one,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, div_one, zero_add] at htail ⊢
    linarith
  have hRHS_gt : (1 : ℝ) < ∑' n : ℕ, (1 / 2 : ℝ) ^ (3 * n.choose 2) /
      TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n * (-(-(1 / 2 : ℝ))) ^ n := by
    have hle := hs_neg.sum_le_tsum (Finset.range 2) fun n _ ↦ by
      have hpos := TauCeti.qPochhammer_pos (a := (1 / 4 : ℝ)) (q := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) n
      rw [neg_neg]; positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
    simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
      Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2),
      Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), mul_zero, pow_zero, pow_one, div_one,
      neg_neg] at hle
    linarith
  linarith

end Corollary10AndSpecializations

section Corollary24AndSpecializations

/-- Corollary 24 (`cimart.tex:1854-1866`, `coro24`): $v = w = q$, $t \mapsto -t$, $s \mapsto -s$
specialization of `theo_rogers`. -/
theorem coro24 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q u t s x y : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (htx : ∀ j : ℕ, t * x * q ^ j ≠ 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * deformedHomogPoly x y u q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q *
        ∑' k : ℕ, (q * u) ^ (k.choose 2) *
          ((-t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
            TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.deformedBasicHypergeom ![0] ![s * x * q ^ k] q u (u ^ k * s * y) := by
  have huq : ‖u * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq
  have htr := theo_rogers (u := u) (v := q) (w := q) (t := -t) (s := -s) (x := x) (y := y)
    hq (Or.inl hq) (Or.inl hq) hu (Or.inl huq) (Or.inl huq)
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * deformedHomogPoly x y u q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        deformedHomogPoly x y u q (n + m) *
          (q ^ (n.choose 2) * q ^ (m.choose 2) * (-t) ^ n * (-s) ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by
      rw [pow_add (-1 : 𝕜), pow_add q, neg_pow t n, neg_pow s m]; ring
  rw [hlhs, htr, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsplit_t := qPochhammerInf_split_div' hq htx k
  have hsplit_s := qPochhammerInf_split_div' hq hsx k
  rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hsplit_sn := qPochhammerInf_split_div' hq
    (fun j h ↦ hsx (k + j) (by rwa [pow_add, ← mul_assoc])) n
  rw [show (-t) * q ^ k * x = -(t * x * q ^ k) by ring,
    show (-s) * q ^ k * q ^ n * x = -(s * x * q ^ k * q ^ n) by ring,
    QCalculus.deformedQExp_self_mid hq, QCalculus.deformedQExp_self_mid hq,
    hsplit_t, hsplit_sn, hsplit_s, deformedPhi11_zero_term',
    show u ^ k * (-s) * y = -(u ^ k * s * y) by ring, neg_pow (u ^ k * s * y) n,
    show (-t) * y = -t * y by ring, show u * q = q * u by ring]
  ring

/-- Corollary 24 bullet 1 (`cimart.tex:1869-1880`, `r_n`): $u = 1$ specialization. -/
theorem coro24_rogersSzego {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1)
    (htx : ∀ j : ℕ, t * x * q ^ j ≠ 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * QCalculus.rogersSzego (n + m) q x y *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q *
        ∑' k : ℕ, q ^ (k.choose 2) *
          ((-t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
            TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.phi11 0 (s * x * q ^ k) q (s * y) := by
  have hc := coro24 (u := (1 : 𝕜)) (t := t) (s := s) (x := x) (y := y) hq norm_one.le htx hsx
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * QCalculus.rogersSzego (n + m) q x y *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : 𝕜) ^ (n + m) * deformedHomogPoly x y 1 q (n + m) *
          (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [deformedHomogPoly_one_mid]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [mul_one, one_pow, one_mul, QCalculus.deformedBasicHypergeom_one_left,
    QCalculus.phi11_def]

/-- Repaired Corollary 24 bullet 2 (`cimart.tex:1882-1893`, `P_n`) with $q^{k (k - 1)}$,
$(t y)^k$, and $+(q^k s y)$. -/
theorem coro24_cauchyPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1)
    (htx : ∀ j : ℕ, t * x * q ^ j ≠ 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * cauchyPoly x y q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q *
        ∑' k : ℕ, q ^ (k * (k - 1)) *
          ((t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
            TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.phi01 (s * x * q ^ k) q (q ^ k * s * y) := by
  have hc := coro24 (u := q) (t := t) (s := s) (x := x) (y := -y) hq hq.le htx hsx
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * cauchyPoly x y q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : 𝕜) ^ (n + m) * deformedHomogPoly x (-y) q q (n + m) *
          (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [cauchyPoly_eq_deformedHomogPoly]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [deformedPhi11_zero_self_eq_phi01, show -(q ^ k * s * (-y)) = q ^ k * s * y by ring,
    show -t * (-y) = t * y by ring, ← sq, ← pow_mul, two_mul_choose_two_eq]

/-- Disproof of the literal exponent $q^{k^2}$ and signs $(-t y)^k$ and $-(q^k s y)$ in
`cimart.tex:1886-1892` (`coro24` bullet 2, $\mathrm{P}_n$) at $x = 0, y = 1, t = 0, s = 1/2,
q = 1/2$. -/
theorem coro24_cauchyPoly_cimart_false :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℝ) ^ (n + m) * cauchyPoly 0 1 (1 / 2) (n + m) *
        ((1 / 2 : ℝ) ^ (n.choose 2 + m.choose 2) * (0 : ℝ) ^ n * (1 / 2) ^ m /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) n * TauCeti.qPochhammer (1 / 2) (1 / 2) m))) ≠
      TauCeti.qPochhammerInf ((0 : ℝ) * 0) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 0) (1 / 2) *
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k ^ 2) *
          ((-(0 : ℝ) * 1) ^ k / (TauCeti.qPochhammer ((0 : ℝ) * 0) (1 / 2) k *
            TauCeti.qPochhammer ((1 / 2 : ℝ) * 0) (1 / 2) k *
            TauCeti.qPochhammer (1 / 2) (1 / 2) k)) *
          QCalculus.phi01 ((1 / 2 : ℝ) * 0 * (1 / 2) ^ k) (1 / 2)
            (-((1 / 2 : ℝ) ^ k * (1 / 2) * 1)) := by
  have hrep := coro24_cauchyPoly (𝕜 := ℝ) (q := 1 / 2) (t := 0) (s := 1 / 2) (x := 0) (y := 1)
    (by norm_num) (fun j ↦ by simp) (fun j ↦ by simp)
  rw [hrep, zero_mul, mul_zero, TauCeti.qPochhammerInf_zero_left, one_mul, one_mul,
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]),
    tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
  simp only [Nat.zero_sub, mul_zero, zero_pow (by norm_num : 2 ≠ 0), pow_zero,
    TauCeti.qPochhammer_zero, mul_one, div_one, one_mul, neg_zero]
  exact ne_of_gt (lt_of_lt_of_le phi01_zero_half_neg_lt_two phi01_zero_half_ge_two)

/-- Corollary 24 bullet 3 (`cimart.tex:1895-1906`, `S_n`): $u = q^2$, $y \mapsto q y$
specialization. -/
theorem coro24_homogStieltjesWigert {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t s x y : 𝕜} (hq : ‖q‖ < 1)
    (htx : ∀ j : ℕ, t * x * q ^ j ≠ 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * homogStieltjesWigert x y q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q *
        ∑' k : ℕ, q ^ ((3 * k ^ 2 - k) / 2) *
          ((-t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
            TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.basicHypergeom ![] ![s * x * q ^ k, 0] q (q ^ (2 * k + 1) * s * y) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hc := coro24 (u := q ^ 2) (t := t) (s := s) (x := x) (y := q * y) hq hq2.le htx hsx
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : 𝕜) ^ (n + m) * homogStieltjesWigert x y q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : 𝕜) ^ (n + m) * deformedHomogPoly x (q * y) (q ^ 2) q (n + m) *
          (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [homogStieltjesWigert_eq_deformedHomogPoly]
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [deformedPhi11_zero_sq_eq_phi02, show q * q ^ 2 = q ^ 3 by ring, ← pow_mul q 3 (k.choose 2),
    show -t * (q * y) = q * (-t * y) by ring, mul_pow q (-t * y) k, ← pow_mul q 2 k,
    show q ^ (2 * k) * s * (q * y) = q ^ (2 * k + 1) * s * y by rw [pow_succ]; ring,
    show q ^ (3 * k.choose 2) * (q ^ k * (-t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
      TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) =
      (q ^ (3 * k.choose 2) * q ^ k) * ((-t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
      TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) by ring,
    ← pow_add, three_mul_choose_two_add_eq]

/-- Corollary 24 bullet 4 (`cimart.tex:1908-1920`, `E_n`): $u = \sqrt{q}$ specialization. -/
theorem coro24_extonPoly {q t s x y : ℂ} (hq : ‖q‖ < 1)
    (htx : ∀ j : ℕ, t * x * q ^ j ≠ 1) (hsx : ∀ j : ℕ, s * x * q ^ j ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ (n + m) * extonPoly x y q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q *
        ∑' k : ℕ, (q * q ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          ((-t * y) ^ k / (TauCeti.qPochhammer (t * x) q k *
            TauCeti.qPochhammer (s * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.basicHypergeom ![0]
            ![(s * x * q ^ k) ^ (1 / 2 : ℂ), -((s * x * q ^ k) ^ (1 / 2 : ℂ)),
              -(q ^ (1 / 2 : ℂ))]
            (q ^ (1 / 2 : ℂ)) (q ^ ((k : ℂ) / 2) * s * y) := by
  have hsq : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one' hq
  have hc := coro24 (u := q ^ (1 / 2 : ℂ)) (t := t) (s := s) (x := x) (y := y) hq hsq.le htx hsx
  have hlhs : (∑' n : ℕ, ∑' m : ℕ,
      (-1 : ℂ) ^ (n + m) * extonPoly x y q (n + m) *
        (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m))) =
      ∑' n : ℕ, ∑' m : ℕ,
        (-1 : ℂ) ^ (n + m) * deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q (n + m) *
          (q ^ (n.choose 2 + m.choose 2) * t ^ n * s ^ m /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m)) :=
    tsum_congr fun n ↦ tsum_congr fun m ↦ by rw [extonPoly_eq_deformedHomogPoly']
  rw [hlhs, hc]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [deformedPhi11_zero_sq_eq_phi13 (cpow_half_sq' q) (cpow_half_sq' (s * x * q ^ k)),
    ← Complex.cpow_nat_mul q k (1 / 2 : ℂ), show (k : ℂ) * (1 / 2 : ℂ) = (k : ℂ) / 2 by ring]

end Corollary24AndSpecializations

section NonVacuityWitness

/-- Joint non-vacuity witness showing the hypotheses of `theo_rogers`, `coro9`,
`coro9_cauchyPoly`, `coro10`, and `coro24` are jointly satisfied at rational parameters, with
a concrete nontrivial evaluation at $x = 0, y = 1, t = 0, s = 1/2, q = 1/2$. -/
theorem rogersFormulas_nonvacuity :
    ‖(1 / 2 : ℝ)‖ < 1 ∧ ‖(1 / 2 : ℝ) * (1 / 2)‖ < 1 ∧
      (∀ j : ℕ, (1 / 2 : ℝ) * (1 / 2) * (1 / 2) ^ j ≠ 1) ∧
      2 ≤ ∑' n : ℕ, ∑' m : ℕ,
        (-1 : ℝ) ^ m * cauchyPoly 0 1 (1 / 2) (n + m) *
          ((1 / 2 : ℝ) ^ (m.choose 2) * (0 : ℝ) ^ n * (1 / 2) ^ m /
            (TauCeti.qPochhammer (1 / 2) (1 / 2) n *
              TauCeti.qPochhammer (1 / 2) (1 / 2) m)) := by
  refine ⟨by norm_num, by norm_num, fun j h ↦ ?_, ?_⟩
  · have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : ‖(1 / 2 : ℝ) * (1 / 2) * (1 / 2) ^ j‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow]; norm_num; linarith
    rw [h, norm_one] at hn; exact lt_irrefl 1 hn
  · rw [coro10_cauchyPoly (𝕜 := ℝ) (q := 1 / 2) (t := 0) (s := 1 / 2) (x := 0) (y := 1)
      (by norm_num) (by norm_num) (fun j ↦ by simp),
      mul_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, div_one, one_mul,
      tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
    simpa using phi01_zero_half_ge_two

end NonVacuityWitness

end Papers.arxiv_2409_06878
