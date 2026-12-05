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
# Sections 6.3 and 6.4: Mehler and Srivastava--Agarwal Formulas

Formalization of Sections 6.3 and 6.4 (`cimart.tex:1369-1559`) of
Ronald Orozco López, *Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7):

1. **Mehler's formula** (`theo_mehler`) for $\mathrm{R}_n(x, y; u \mid q)
   \mathrm{R}_n(z, w; v \mid q)$ and all 11 polynomial specializations: $\mathrm{h}_n \mathrm{h}_n$,
   $\mathrm{r}_n \mathrm{r}_n$, $\mathrm{P}_n \mathrm{P}_n$ (`eqn_mehlerPP`),
   $\mathrm{S}_n \mathrm{S}_n$, $\mathrm{E}_n \mathrm{E}_n$, $\mathrm{r}_n \mathrm{P}_n$,
   $\mathrm{r}_n \mathrm{S}_n$, $\mathrm{r}_n \mathrm{E}_n$, $\mathrm{S}_n \mathrm{P}_n$,
   $\mathrm{S}_n \mathrm{E}_n$, and $\mathrm{E}_n \mathrm{P}_n$, together with counterexamples and
   repairs for the five erroneous specializations.
2. **Srivastava--Agarwal generating functions** (`coro8`) for $\mathrm{R}_n(x, y; u \mid q)$ and
   all 3 polynomial specializations ($\mathrm{r}_n$, $\mathrm{S}_n$, and $\mathrm{E}_n$), with a
   counterexample and repair for $\mathrm{E}_n$.

## Main declarations

* `mehler_deformedHomogPoly`, `mehler_rogersSzegoUnivar`, `mehler_rogersSzego`,
  `mehler_cauchyPoly`, `mehler_homogStieltjesWigert_cimart_false`, `mehler_homogStieltjesWigert`,
  `mehler_extonPoly_cimart_false`, `mehler_extonPoly`, `mehler_rogersSzego_cauchyPoly`,
  `mehler_rogersSzego_homogStieltjesWigert_cimart_false`,
  `mehler_rogersSzego_homogStieltjesWigert_cimart_exp_false`,
  `mehler_rogersSzego_homogStieltjesWigert`, `mehler_rogersSzego_extonPoly`,
  `mehler_homogStieltjesWigert_cauchyPoly`, `mehler_homogStieltjesWigert_extonPoly_cimart_false`,
  `mehler_homogStieltjesWigert_extonPoly`, `mehler_extonPoly_cauchyPoly_cimart_false`,
  `mehler_extonPoly_cauchyPoly`.
* `srivastavaAgarwal_deformedHomogPoly`, `srivastavaAgarwal_rogersSzego`,
  `srivastavaAgarwal_homogStieltjesWigert`, `srivastavaAgarwal_extonPoly_cimart_false`,
  `srivastavaAgarwal_extonPoly`.

## Source correspondence

* `cimart.tex:1370-1392` (`theo_mehler`): `mehler_deformedHomogPoly`.
* `cimart.tex:1394-1503`: `mehler_rogersSzegoUnivar` (`L1394-1399`), `mehler_rogersSzego`
  (`L1400-1405`), `mehler_cauchyPoly` (`L1407-1416`, `eqn_mehlerPP`),
  `mehler_homogStieltjesWigert*` (`L1418-1423`), `mehler_extonPoly*` (`L1425-1443`),
  `mehler_rogersSzego_cauchyPoly` (`L1448-1457`),
  `mehler_rogersSzego_homogStieltjesWigert*` (`L1459-1471`),
  `mehler_rogersSzego_extonPoly` (`L1473-1483`),
  `mehler_homogStieltjesWigert_cauchyPoly` (`L1485-1490`),
  `mehler_homogStieltjesWigert_extonPoly*` (`L1491-1496`),
  `mehler_extonPoly_cauchyPoly*` (`L1498-1503`).
* `cimart.tex:1515-1558` (`coro8` and specializations): `srivastavaAgarwal_deformedHomogPoly`,
  `srivastavaAgarwal_rogersSzego`, `srivastavaAgarwal_homogStieltjesWigert`,
  `srivastavaAgarwal_extonPoly_cimart_false`, `srivastavaAgarwal_extonPoly`.

## Formalization Notes

* `cimart.tex:1422`: writes $q^{4 k^2}$ and $(t x y)^k$ instead of $q^{2 k^2}$ and $(t w y)^k$
  (`mehler_homogStieltjesWigert_cimart_false`, `mehler_homogStieltjesWigert`).
* `cimart.tex:1434, 1441`: writes base $q$ instead of $\sqrt{q}$ in both ${}_1\phi_1$ factors
  (`mehler_extonPoly_cimart_false`, `mehler_extonPoly`).
* `cimart.tex:1463-1470`: writes $(t y z, t z w; q)_\infty^{-1}$ instead of
  $(t y z, t z x; q)_\infty^{-1}$, and $q^{2 n - 1}$ instead of $q^{2 n + 1}$ in ${}_1\phi_2$
  (`mehler_rogersSzego_homogStieltjesWigert_cimart_false`,
  `mehler_rogersSzego_homogStieltjesWigert_cimart_exp_false`,
  `mehler_rogersSzego_homogStieltjesWigert`).
* `cimart.tex:1495`: writes $q^{(5 k^2 - k)/2}$ instead of $q^{(5 k^2 - k)/4}$
  (`mehler_homogStieltjesWigert_extonPoly_cimart_false`, `mehler_homogStieltjesWigert_extonPoly`).
* `cimart.tex:1502`: omits $(-1)^k$ (`mehler_extonPoly_cauchyPoly_cimart_false`,
  `mehler_extonPoly_cauchyPoly`).
* `cimart.tex:1550-1558`: writes $(t y; q)_\infty$, $(t y; q)_k$, $(t a y)^k$, and $+t a x q^{k/2}$
  instead of $(a t x; q)_\infty$, $(a t x; q)_k$, $(-a t y)^k$, and $-t y q^{k/2}$
  (`srivastavaAgarwal_extonPoly_cimart_false`, `srivastavaAgarwal_extonPoly`).
-/

public section

namespace Papers.arxiv_2409_06878

section PrivateHelpers

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  cases k with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma three_mul_choose_two_add (k : ℕ) : 3 * k.choose 2 + k = (3 * k ^ 2 - k) / 2 := by
  have := two_mul_choose_two_add k; omega

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma norm_cpow_half_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  have hnorm : ‖q ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by rw [← norm_pow, cpow_half_sq]; exact hq
  nlinarith [norm_nonneg (q ^ (1 / 2 : ℂ))]

private lemma q_mul_sqq_pow_choose_two (q : ℂ) (k : ℕ) :
    (q * q ^ (1 / 2 : ℂ)) ^ (k.choose 2) = q ^ ((3 : ℂ) / 2 * (k.choose 2 : ℂ)) := by
  by_cases hq0 : q = 0
  · subst hq0; by_cases hc : k.choose 2 = 0
    · simp [hc]
    · simp [hc, Complex.zero_cpow, zero_pow hc]
  · rw [show q * q ^ (1 / 2 : ℂ) = q ^ (3 / 2 : ℂ) by
      nth_rw 1 [← Complex.cpow_one q]; rw [← Complex.cpow_add _ _ hq0]; norm_num,
      ← Complex.cpow_nat_mul]; congr 1; ring

private lemma stieltjes_exton_qpow (q : ℂ) (k : ℕ) :
    q ^ (k ^ 2) * (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) = q ^ (((5 * k ^ 2 - k : ℕ) : ℂ) / 4) := by
  have h5 : 4 * k ^ 2 + 2 * k.choose 2 = 5 * k ^ 2 - k := by
    have := two_mul_choose_two_add k; omega
  nth_rw 1 [← show (q ^ (1 / 4 : ℂ)) ^ (4 : ℕ) = q by rw [← Complex.cpow_nat_mul]; norm_num]
  rw [← show (q ^ (1 / 4 : ℂ)) ^ (2 : ℕ) = q ^ (1 / 2 : ℂ) by rw [← Complex.cpow_nat_mul]; norm_num,
    ← pow_mul, ← pow_mul, ← pow_add, h5, ← Complex.cpow_nat_mul]; congr 1; ring

private lemma norm_pow_mul_lt_one {𝕜 : Type*} [NormedField 𝕜] {q c : 𝕜} (hq : ‖q‖ < 1)
    (hc : ‖c‖ < 1) (k : ℕ) : ‖c * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hc

private lemma qPochhammerInf_split_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ k) q = TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q k :=
  eq_div_of_mul_eq (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j)
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k])

private lemma inv_qPochhammerInf_split_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (k : ℕ) :
    (TauCeti.qPochhammerInf (c * q ^ k) q)⁻¹ =
      TauCeti.qPochhammer c q k / TauCeti.qPochhammerInf c q :=
  eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc) (by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k, mul_comm, mul_inv_cancel_right₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_mul_lt_one hq hc k))])

private lemma qBinom_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k m : ℕ} (hkm : k ≤ m) : QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m =
      (TauCeti.qPochhammer q q k)⁻¹ * (TauCeti.qPochhammer q q (m - k))⁻¹ := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkm, div_div,
    mul_comm (TauCeti.qPochhammer q q k * _), ← div_div,
    div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m), one_div, mul_inv]

private lemma norm_inv_qPochhammer_self_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) : ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  rw [show (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ k) q / TauCeti.qPochhammerInf q q from eq_div_of_mul_eq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) (by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k,
        inv_mul_cancel_left₀ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k)]), norm_div]
  refine div_le_div_of_nonneg_right ((TauCeti.norm_qPochhammerInf_le hq _).trans ?_) (norm_nonneg _)
  have hqk := (norm_pow_mul_lt_one hq hq k).le
  exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)) (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q) hqk) (sub_pos.mpr hq).le))
    (Real.exp_nonneg _) (by norm_num)

private lemma summable_norm_mul_choose_two {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q u z : 𝕜} (hq : ‖q‖ < 1) (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    Summable fun n : ℕ ↦ ‖u‖ ^ (n.choose 2) * ‖z‖ ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((QCalculus.summable_norm_deformedQExpTerm hq huz).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  rw [show ‖u‖ ^ n.choose 2 * ‖z‖ ^ n = ‖TauCeti.qPochhammer q q n‖ *
      ‖QCalculus.deformedQExpTerm q u z n‖ by rw [QCalculus.deformedQExpTerm_def, norm_mul,
    norm_div, norm_pow, norm_pow, mul_left_comm, mul_div_cancel₀ _
      (norm_ne_zero_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n))]]
  exact mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq n) (norm_nonneg _)

private lemma summable_conv_nonneg {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) :
    Summable fun k ↦ ∑ j ∈ Finset.range (k + 1), f j * g (k - j) :=
  (hasSum_sum_range_mul_of_summable_norm (hf.congr fun n ↦ (Real.norm_of_nonneg (hf0 n)).symm)
    (hg.congr fun n ↦ (Real.norm_of_nonneg (hg0 n)).symm)).summable

private noncomputable def mehlerDiagTerm {𝕜 : Type*} [NormedField 𝕜]
    (q t u v x y z w : 𝕜) (k m : ℕ) : 𝕜 :=
  QAnalogue.qBinom q (m + k) k * u ^ (k.choose 2) * x ^ m * y ^ k *
    deformedHomogPoly z w v q (m + k) * (t ^ (m + k) / TauCeti.qPochhammer q q (m + k))

private lemma summable_mehlerDiagTerm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t u v x y z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1) (hu : ‖u‖ ≤ 1)
    (hvwx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * w * x‖ < 1))
    (huvwy : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * w * y‖ < 1))
    (huyz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖t * y * z‖ < 1)) :
    Summable (Function.uncurry (mehlerDiagTerm q t u v x y z w)) := by
  let A : ℕ → ℝ := fun n ↦ ‖t * z * x‖ ^ n
  let α : ℕ → ℝ := fun n ↦ ‖u‖ ^ (n.choose 2) * ‖t * y * z‖ ^ n
  let β : ℕ → ℝ := fun n ↦ ‖u * v‖ ^ (n.choose 2) * ‖t * w * y‖ ^ n
  let γ : ℕ → ℝ := fun n ↦ ‖v‖ ^ (n.choose 2) * ‖t * w * x‖ ^ n
  have hA := summable_geometric_of_lt_one (norm_nonneg _) htzx
  have hc1 := summable_conv_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (summable_norm_mul_choose_two hq huvwy) (summable_norm_mul_choose_two hq huyz)
  have hc2 := summable_conv_nonneg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (summable_norm_mul_choose_two hq hvwx) hA
  let C_q : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C_b : ℝ := 2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  refine Summable.of_norm_bounded (((hc1.mul_of_nonneg hA
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (fun _ ↦ by positivity)).add
      ((summable_norm_mul_choose_two hq huvwy).mul_of_nonneg hc2 (fun _ ↦ by positivity)
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))).mul_left (C_q ^ 2 * C_b))
    fun ⟨k, m⟩ ↦ ?_
  have hbin := qBinom_div_qPochhammer hq (Nat.le_add_left k m); rw [Nat.add_sub_cancel] at hbin
  have hv : ‖v‖ ≤ 1 := hvwx.elim le_of_lt And.left
  let g : ℕ → ℝ := fun j ↦ ‖u‖ ^ (k.choose 2) * ‖v‖ ^ (j.choose 2) *
    ‖x‖ ^ m * ‖y‖ ^ k * ‖z‖ ^ (m + k - j) * ‖w‖ ^ j * ‖t‖ ^ (m + k)
  have hpow_ch {a : 𝕜} {n r : ℕ} (ha : ‖a‖ ≤ 1) (hr : r ≤ n) :
      ‖a‖ ^ n.choose 2 ≤ ‖a‖ ^ (n - r).choose 2 * ‖a‖ ^ r.choose 2 := by
    have := choose_two_add (n - r) r; rw [Nat.sub_add_cancel hr] at this
    rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg a) ha (by omega)
  have hsum_le : ∑ j ∈ Finset.range (m + k + 1), g j ≤
      (∑ d ∈ Finset.range (k + 1), β d * α (k - d)) * A m +
        β k * ∑ b ∈ Finset.range (m + 1), γ b * A (m - b) := by
    refine (show ∑ j ∈ Finset.range (m + k + 1), g j ≤ (∑ j ∈ Finset.range (k + 1), g j) +
        ∑ b ∈ Finset.range (m + 1), g (k + b) by
      rw [show m + k + 1 = k + (m + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ g k]
      linarith [show 0 ≤ g k by positivity]).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun d hd ↦ ?_) (Finset.sum_le_sum fun b hb ↦ ?_)
    · have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [show g d = ‖u‖ ^ k.choose 2 * ‖v‖ ^ d.choose 2 * (‖t * z * x‖ ^ m *
          ‖t * y * z‖ ^ (k - d) * ‖t * w * y‖ ^ d) by
        dsimp [g]; rw [show m + k - d = m + (k - d) by omega, show m + k = m + (k - d) + d by
          omega, show ‖y‖ ^ k = ‖y‖ ^ (k - d) * ‖y‖ ^ d by rw [← pow_add, Nat.sub_add_cancel hdk]]
        simp only [pow_add, norm_mul]; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpow_ch hu hdk)
        (by positivity)) (by positivity)).trans_eq (by
          dsimp [A, α, β]; simp only [norm_mul, mul_pow]; ring)
    · have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hv_le := hpow_ch hv (Nat.le_add_left b k); rw [Nat.add_sub_cancel] at hv_le
      rw [show g (k + b) = ‖u‖ ^ k.choose 2 * ‖v‖ ^ (k + b).choose 2 * (‖t * z * x‖ ^ (m - b) *
          ‖t * w * x‖ ^ b * ‖t * w * y‖ ^ k) by
        dsimp [g]; rw [show m + k - (k + b) = m - b by omega, show m + k = (m - b) + b + k by
          omega, show ‖x‖ ^ m = ‖x‖ ^ (m - b) * ‖x‖ ^ b by rw [← pow_add, Nat.sub_add_cancel hbm]]
        simp only [pow_add, norm_mul]; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (by positivity))
        (by positivity)).trans_eq (by dsimp [A, β, γ]; simp only [norm_mul, mul_pow]; ring)
  dsimp only [Function.uncurry_def]
  rw [show mehlerDiagTerm q t u v x y z w k m = (TauCeti.qPochhammer q q k)⁻¹ *
      (TauCeti.qPochhammer q q m)⁻¹ * ∑ j ∈ Finset.range (m + k + 1), QAnalogue.qBinom q (m + k) j *
        u ^ (k.choose 2) * v ^ (j.choose 2) * x ^ m * y ^ k * z ^ (m + k - j) * w ^ j *
        t ^ (m + k) by dsimp [mehlerDiagTerm]; rw [deformedHomogPoly_def, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← hbin]; ring,
    norm_mul, norm_mul]
  have hsum_qbin :
      ‖∑ j ∈ Finset.range (m + k + 1), QAnalogue.qBinom q (m + k) j * u ^ (k.choose 2) *
          v ^ (j.choose 2) * x ^ m * y ^ k * z ^ (m + k - j) * w ^ j * t ^ (m + k)‖ ≤
        C_b * (((∑ d ∈ Finset.range (k + 1), β d * α (k - d)) * A m +
          β k * ∑ b ∈ Finset.range (m + 1), γ b * A (m - b))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range (m + k + 1),
          ‖QAnalogue.qBinom q (m + k) j * u ^ (k.choose 2) * v ^ (j.choose 2) *
            x ^ m * y ^ k * z ^ (m + k - j) * w ^ j * t ^ (m + k)‖
        ≤ ∑ j ∈ Finset.range (m + k + 1), C_b * g j := Finset.sum_le_sum fun j _ ↦ by
          simp only [norm_mul, norm_pow, g]
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right (QCalculus.norm_qBinom_le hq (m + k) j) (by positivity)
      _ = C_b * ∑ j ∈ Finset.range (m + k + 1), g j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  refine (mul_le_mul ((mul_le_mul (norm_inv_qPochhammer_self_le hq k)
      (norm_inv_qPochhammer_self_le hq m) (norm_nonneg _) (by positivity)).trans_eq (sq C_q).symm)
    hsum_qbin (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hasSum_rogersSzego_pow_ball {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t v x z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1)
    (hvwx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * w * x‖ < 1)) : ∃ r : ℝ, 0 < r ∧ ‖x‖ < r ∧
      (∀ s : 𝕜, ‖s‖ < r → Summable fun m : ℕ ↦
        ‖deformedHomogPoly z w v q m * t ^ m / TauCeti.qPochhammer q q m‖ * ‖s‖ ^ m) ∧
      (∀ s : 𝕜, ‖s‖ < r →
        QCalculus.deformedQExp q v (t * w * s) * QCalculus.deformedQExp q 1 (t * z * s) =
          ∑' m : ℕ, (deformedHomogPoly z w v q m * t ^ m / TauCeti.qPochhammer q q m) * s ^ m) := by
  obtain ⟨r₁, hr₁, hxr₁, hdom₁⟩ :=
    deformedQExp_radius_pos_and_bound (u := (1 : 𝕜)) (Or.inr ⟨norm_one.le, htzx⟩)
  obtain ⟨r₂, hr₂, hxr₂, hdom₂⟩ := deformedQExp_radius_pos_and_bound hvwx
  have h1 s (hs : ‖s‖ < min r₁ r₂) : ‖z * (t * s)‖ < 1 := (hdom₁ s
    (hs.trans_le (min_le_left _ _))).elim (fun h ↦ by norm_num at h) fun ⟨_, h⟩ ↦ by
    rwa [show z * (t * s) = t * z * s by ring]
  have h2 s (hs : ‖s‖ < min r₁ r₂) : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖w * (t * s)‖ < 1) := (hdom₂ s
    (hs.trans_le (min_le_right _ _))).imp id fun ⟨hv, h⟩ ↦
      ⟨hv, by rwa [show w * (t * s) = t * w * s by ring]⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, lt_min hxr₁ hxr₂, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (summable_conv_nonneg
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (QCalculus.summable_norm_deformedQExpTerm
        hq (h2 s hs)) (QCalculus.summable_norm_deformedQExpTerm hq (Or.inr ⟨norm_one.le, h1 s hs⟩)))
    rw [← norm_pow s m, ← norm_mul, show (deformedHomogPoly z w v q m * t ^ m /
        TauCeti.qPochhammer q q m) * s ^ m = ∑ k ∈ Finset.range (m + 1),
        QCalculus.deformedQExpTerm q v (w * (t * s)) k *
          QCalculus.deformedQExpTerm q 1 (z * (t * s)) (m - k) by
      rw [deformedHomogPoly_def, Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show QAnalogue.qBinom q m k * v ^ k.choose 2 * z ^ (m - k) * w ^ k * t ^ m /
            TauCeti.qPochhammer q q m * s ^ m = (QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m)
              * (v ^ k.choose 2 * z ^ (m - k) * w ^ k * (t * s) ^ k * (t * s) ^ (m - k)) by
          rw [mul_assoc _ ((t * s) ^ k), ← pow_add, Nat.add_sub_cancel' hkm, mul_pow]; ring,
        qBinom_div_qPochhammer hq hkm, QCalculus.deformedQExpTerm_def,
        QCalculus.deformedQExpTerm_def]
      simp only [one_pow, one_mul, mul_pow, div_eq_mul_inv]; ring]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
  · rw [mul_comm (QCalculus.deformedQExp q v _), show t * z * s = z * (t * s) by ring,
      show t * w * s = w * (t * s) by ring, rogersSzego_gf z w (t * s) hq (h1 s hs) (h2 s hs)]
    exact tsum_congr fun m ↦ by rw [mul_pow]; ring

private lemma tsum_qPochhammer_phi11 {𝕜 : Type*} [NormedField 𝕜] (a c q z : 𝕜) :
    (∑' k : ℕ, q ^ (k.choose 2) * ((-z) ^ k * TauCeti.qPochhammer a q k /
      (TauCeti.qPochhammer c q k * TauCeti.qPochhammer q q k))) = QCalculus.phi11 a c q z := by
  rw [QCalculus.phi11_eq_tsum]; exact tsum_congr fun k ↦ by rw [neg_pow z k]; ring

private lemma qPochhammer_quarter_pos {a : ℝ} (ha : a < 1) (k : ℕ) :
    0 < TauCeti.qPochhammer a (1 / 4 : ℝ) k :=
  TauCeti.qPochhammer_pos ha (by norm_num) (by norm_num) k

private lemma qPochhammer_self_ge_two_thirds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4) (m : ℕ) :
    (2 / 3 : ℝ) ≤ TauCeti.qPochhammer q q m := by
  have h : ∀ k : ℕ, (2 / 3 : ℝ) + 1 / 3 * (1 / 4 : ℝ) ^ k ≤ TauCeti.qPochhammer q q k :=
    Nat.rec (by norm_num) fun k ih ↦ by
      have h14k : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hqpow : q * q ^ k ≤ 1 / 4 * (1 / 4) ^ k :=
        mul_le_mul hq1 (pow_le_pow_left₀ hq0 hq1 k) (pow_nonneg hq0 k) (by norm_num)
      have hmul := mul_le_mul ih (show 1 - (1 / 4 : ℝ) * (1 / 4) ^ k ≤ 1 - q * q ^ k by linarith)
        (by nlinarith) (TauCeti.qPochhammer_pos (a := q) (q := q) (by linarith) hq0
          (by linarith) k).le
      have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      rw [TauCeti.qPochhammer_succ, pow_succ']; nlinarith
  linarith [h m, show (0 : ℝ) ≤ 1 / 3 * (1 / 4 : ℝ) ^ m by positivity]

private lemma qPochhammer_quarter_inv_le (k : ℕ) :
    (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k)⁻¹ ≤ 3 / 2 :=
  ((inv_le_inv₀ (qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) k) (by norm_num)).mpr
    (qPochhammer_self_ge_two_thirds (by norm_num) le_rfl k)).trans_eq (by norm_num)

private lemma qPochhammer_le_one_real {c q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (m : ℕ) : TauCeti.qPochhammer c q m ≤ 1 :=
  Nat.rec (by simp) (fun m ih ↦ by rw [TauCeti.qPochhammer_succ]; exact (mul_le_of_le_one_right
    (TauCeti.qPochhammer_pos hc1 hq0 hq1 m).le (sub_le_self _ (by positivity))).trans ih) m

private lemma qPochhammer_div_self_le {a q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k ≤ 3 / 2 :=
  (div_le_div₀ zero_le_one (qPochhammer_le_one_real hq0 (by linarith) ha0 ha1 k) (by norm_num)
    (qPochhammer_self_ge_two_thirds hq0 hq1 k)).trans_eq (by norm_num)

private lemma qPochhammerInf_pos_real {c q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc1 : ‖c‖ < 1) (hc' : c < 1) : 0 < TauCeti.qPochhammerInf c q :=
  lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hq0]) c)
    (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hc' hq0 hq1.le m).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0]) hc1).symm

private lemma deformedQExp_bounds_real {q u b a : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hu0 : 0 ≤ u)
    (hua : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a‖ < 1)) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    0 < QCalculus.deformedQExp q u b ∧
      QCalculus.deformedQExp q u b ≤ QCalculus.deformedQExp q u a := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hp m := (TauCeti.qPochhammer_pos hq1 hq0 hq1.le m).le
  have hle m : QCalculus.deformedQExpTerm q u b m ≤ QCalculus.deformedQExpTerm q u a m := by
    have := hp m; have := hb0.trans hba; simp only [QCalculus.deformedQExpTerm_def]; gcongr
  have hsa := (QCalculus.summable_norm_deformedQExpTerm hq hua).of_norm
  have hsb := Summable.of_nonneg_of_le (fun m ↦ by
    have := hp m; rw [QCalculus.deformedQExpTerm_def]; positivity) hle hsa
  rw [QCalculus.deformedQExp_eq_tsum, QCalculus.deformedQExp_eq_tsum]
  exact ⟨zero_lt_one.trans_le ((hsb.le_tsum 0 fun m _ ↦ by
    have := hp m; rw [QCalculus.deformedQExpTerm_def]; positivity).trans_eq'
    (by simp [QCalculus.deformedQExpTerm_def])), hsb.tsum_le_tsum hle hsa⟩

private lemma rogersRamanujanQExp_bounds_real (q x : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < QCalculus.rogersRamanujanQExp q x ∧
      QCalculus.rogersRamanujanQExp q x ≤ QCalculus.rogersRamanujanQExp q 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg hq0]; exact pow_lt_one₀ hq0 hq1 two_ne_zero
  simp only [QCalculus.rogersRamanujanQExp_def]
  exact deformedQExp_bounds_real hq0 hq1 (sq_nonneg q) (Or.inl hq2) (mul_nonneg hq0 hx0)
    (mul_le_mul_of_nonneg_left hx1 hq0)

private lemma deformedQExp_quarter_half_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 < QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) x ∧ QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) x
      ≤ QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) (1 / 2) :=
  deformedQExp_bounds_real (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) hx0 hx1

private lemma tsum_lt_tsum_of_nonneg_le_geom {f g : ℕ → ℝ} (C r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hf0 : ∀ k, 0 ≤ f k) (hle : ∀ k, f k ≤ g k)
    (hg_le : ∀ k, g k ≤ C * r ^ k) (k₀ : ℕ) (hlt : f k₀ < g k₀) : ∑' k, f k < ∑' k, g k :=
  have hsg : Summable g := Summable.of_nonneg_of_le (fun k ↦ (hf0 k).trans (hle k)) hg_le
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  (Summable.of_nonneg_of_le hf0 hle hsg).tsum_lt_tsum hle hlt hsg

private lemma neg_one_pow_sq {R : Type*} [Ring R] (n : ℕ) : ((-1 : R) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma tsum_eq_ofReal_tsum {f : ℕ → ℂ} {g : ℕ → ℝ} (h : ∀ k : ℕ, f k = ((g k : ℝ) : ℂ)) :
    (∑' k : ℕ, f k) = ((∑' k : ℕ, g k : ℝ) : ℂ) := by rw [Complex.ofReal_tsum]; exact tsum_congr h

private lemma qPochhammer_ofReal (a q : ℝ) (n : ℕ) :
    TauCeti.qPochhammer (a : ℂ) (q : ℂ) n = ((TauCeti.qPochhammer a q n : ℝ) : ℂ) :=
  (TauCeti.map_qPochhammer Complex.ofRealHom a q n).symm

private lemma qPochhammer_half_quarter_ne (k : ℕ) :
    TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 4) k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ (norm_pow_mul_lt_one (q := (1 / 4 : ℂ))
    (c := 1 / 2) (by norm_num) (by norm_num) j).ne (by rw [h, norm_one])

private lemma deformedQExp_ofReal (q u z : ℝ) :
    QCalculus.deformedQExp (q : ℂ) (u : ℂ) (z : ℂ) = ((QCalculus.deformedQExp q u z : ℝ) : ℂ) := by
  rw [QCalculus.deformedQExp_eq_tsum, QCalculus.deformedQExp_eq_tsum]
  exact tsum_eq_ofReal_tsum fun m ↦ by
    simp only [QCalculus.deformedQExpTerm_def, qPochhammer_ofReal]; push_cast; rfl

private lemma phi11_ofReal (a c q z : ℝ) :
    QCalculus.phi11 (a : ℂ) (c : ℂ) (q : ℂ) (z : ℂ) = ((QCalculus.phi11 a c q z : ℝ) : ℂ) := by
  rw [QCalculus.phi11_eq_tsum, QCalculus.phi11_eq_tsum]
  exact tsum_eq_ofReal_tsum fun m ↦ by simp only [qPochhammer_ofReal]; push_cast; rfl

private lemma summable_alt_of_nonneg {b : ℕ → ℝ} (hb0 : ∀ m, 0 ≤ b m) (hsb : Summable b) :
    Summable fun m : ℕ ↦ (-1 : ℝ) ^ m * b m := hsb.of_norm_bounded fun m ↦ by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hb0 m)]

private lemma extonPoly_eq_deformedHomogPoly (x y q : ℂ) (n : ℕ) :
    extonPoly x y q n = deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q n := by
  rw [extonPoly_def, deformedHomogPoly_def]

private lemma ofReal_cpow_inv_nat (n : ℕ) (hn : n ≠ 0) (x y : ℝ) (hy : 0 ≤ y) (h : y ^ n = x) :
    ((x : ℂ) ^ (1 / (n : ℂ))) = (y : ℂ) := by
  rw [show (1 / (n : ℂ)) = (((1 / (n : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_cpow (h ▸ pow_nonneg hy n), ← h, ← Real.rpow_natCast y n, ← Real.rpow_mul hy,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

private lemma cpow_half_one_quarter : ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) = 1 / 2 := by
  simpa using ofReal_cpow_inv_nat 2 (by norm_num) (1 / 4) (1 / 2) (by norm_num) (by norm_num)

private lemma ne_of_inv_qPochhammerInf_half_mul_lt {q : ℝ} {q' : ℂ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq' : q' = (q : ℂ)) {f g : ℕ → ℂ} {fr gr : ℕ → ℝ} (hf : ∀ k, f k = ((fr k : ℝ) : ℂ))
    (hg : ∀ k, g k = ((gr k : ℝ) : ℂ)) (hlt : ∑' k, gr k < ∑' k, fr k) :
    (TauCeti.qPochhammerInf (1 / 2 : ℂ) q')⁻¹ * ∑' k, f k ≠
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) q')⁻¹ * ∑' k, g k := by
  subst hq'
  have hne : (TauCeti.qPochhammerInf (1 / 2 : ℂ) (q : ℂ))⁻¹ ≠ 0 := inv_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by simpa [Real.norm_of_nonneg hq0] using hq1)
      (by norm_num))
  rw [tsum_eq_ofReal_tsum hf, tsum_eq_ofReal_tsum hg]
  exact fun h ↦ hlt.ne (Complex.ofReal_injective (mul_left_cancel₀ hne h)).symm

end PrivateHelpers

section MehlerFormula

/-- Mehler's formula for deformed homogeneous polynomials (`cimart.tex:1370-1392`, `theo_mehler`):
$\sum_{n=0}^{\infty} \mathrm{R}_n(x, y; u \mid q) \mathrm{R}_n(z, w; v \mid q)
\frac{t^n}{(q; q)_n} = \frac{1}{(t z x; q)_\infty} \sum_{k=0}^{\infty}
(u v)^{\binom{k}{2}} \frac{(t w y)^k (t z x; q)_k}{(q; q)_k}
\mathrm{e}_q(t w x v^k, v) \mathrm{e}_q(t y z u^k, u)$. -/
theorem mehler_deformedHomogPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t u v x y z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1) (hu : ‖u‖ ≤ 1)
    (hvwx : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖t * w * x‖ < 1))
    (huvwy : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖t * w * y‖ < 1))
    (huyz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖t * y * z‖ < 1)) :
    (∑' n : ℕ,
      deformedHomogPoly x y u q n * deformedHomogPoly z w v q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, (u * v) ^ (k.choose 2) *
          ((t * w * y) ^ k * TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) *
          QCalculus.deformedQExp q v (t * w * x * v ^ k) *
          QCalculus.deformedQExp q u (t * y * z * u ^ k) := by
  obtain ⟨r, hr, hxr, hsum, hf⟩ := hasSum_rogersSzego_pow_ball hq htzx hvwx
  let c : ℕ → 𝕜 := fun m ↦ deformedHomogPoly z w v q m * t ^ m / TauCeti.qPochhammer q q m
  have hLHS_diag : (∑' n : ℕ, deformedHomogPoly x y u q n * deformedHomogPoly z w v q n *
      (t ^ n / TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), mehlerDiagTerm q t u v x y z w k (n - k) :=
    tsum_congr fun n ↦ by
      rw [deformedHomogPoly_def, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [mehlerDiagTerm, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hcol_op : (∑' k : ℕ, ∑' m : ℕ, mehlerDiagTerm q t u v x y z w k m) = deformedQExpOp q u y
      (fun s ↦ QCalculus.deformedQExp q v (t * w * s) * QCalculus.deformedQExp q 1 (t * z * s))
      x := by
    rw [deformedQExpOp_eq_tsum]; refine tsum_congr fun k ↦ ?_
    have hderiv := (QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf k).2 x hxr
    rw [hderiv, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [mehlerDiagTerm]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k,
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + k)]
  have hop := deformedQExpOp_mul_deformedQExp (q := q) (u := u) (v := v) (w := (1 : 𝕜))
    (a := t * w) (b := t * z) (x := x) (y := y) hq hvwx (Or.inr ⟨norm_one.le, htzx⟩) hu
    (by simpa only [mul_assoc] using huvwy)
    (by simpa only [mul_one, show t * z * y = t * y * z by ring] using huyz)
  rw [hLHS_diag, tsum_diag_eq_tsum_tsum (summable_mehlerDiagTerm hq htzx hu hvwx huvwy huyz),
    hcol_op, hop, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have htkzx : ‖t * z * q ^ k * x‖ < 1 := by
    rw [show t * z * q ^ k * x = t * z * x * q ^ k by ring]; exact norm_pow_mul_lt_one hq htzx k
  have hsplit := inv_qPochhammerInf_split_div hq htzx k
  rw [show t * z * x * q ^ k = t * z * q ^ k * x by ring] at hsplit
  simp only [mul_one, one_pow, QCalculus.deformedQExp_one_mid hq htkzx, hsplit]
  rw [show t * w * v ^ k * x = t * w * x * v ^ k by ring,
    QCalculus.deformedQExp_eq_tsum (u := u) (z := t * y * z * u ^ k),
    ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [QCalculus.deformedQExpTerm_def]; ring

/-- Mehler's formula for generalized Rogers--Szegő polynomials (`cimart.tex:1400-1405`):
$\sum_{n=0}^{\infty} \mathrm{r}_n(x, y) \mathrm{r}_n(z, w) \frac{t^n}{(q; q)_n} =
\frac{(x y z w t^2; q)_\infty}{(t x z, t x w, t y w, t y z; q)_\infty}$. -/
theorem mehler_rogersSzego {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t x y z w : 𝕜} (hq : ‖q‖ < 1) (htxz : ‖t * x * z‖ < 1) (htxw : ‖t * x * w‖ < 1)
    (htyw : ‖t * y * w‖ < 1) (htyz : ‖t * y * z‖ < 1) :
    (∑' n : ℕ, QCalculus.rogersSzego n q x y * QCalculus.rogersSzego n q z w *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * y * z * w * t ^ 2) q /
        (TauCeti.qPochhammerInf (t * x * z) q * TauCeti.qPochhammerInf (t * x * w) q *
          TauCeti.qPochhammerInf (t * y * w) q * TauCeti.qPochhammerInf (t * y * z) q) := by
  have htzx : ‖t * z * x‖ < 1 := by rwa [mul_right_comm t z x]
  have htwx : ‖t * w * x‖ < 1 := by rwa [mul_right_comm t w x]
  have htwy : ‖t * w * y‖ < 1 := by rwa [mul_right_comm t w y]
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := (1 : 𝕜)) (v := (1 : 𝕜)) (x := x)
    (y := y) (z := z) (w := w) hq htzx norm_one.le (Or.inr ⟨norm_one.le, htwx⟩)
    (Or.inr ⟨by rw [mul_one]; exact norm_one.le, htwy⟩) (Or.inr ⟨norm_one.le, htyz⟩)
  simp only [deformedHomogPoly_one_mid, one_mul, one_pow, mul_one,
    QCalculus.deformedQExp_one_mid hq htwx, QCalculus.deformedQExp_one_mid hq htyz] at hm
  rw [hm, tsum_mul_right, tsum_mul_right, show (∑' k : ℕ, (t * w * y) ^ k *
      TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) = ∑' k : ℕ,
      TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k * (t * w * y) ^ k from
      tsum_congr fun k ↦ by ring, QCalculus.tsum_qBinomial (t * z * x) hq htwy,
    show t * z * x * (t * w * y) = x * y * z * w * t ^ 2 by ring,
    show t * z * x = t * x * z by ring, show t * w * x = t * x * w by ring,
    show t * w * y = t * y * w by ring]; ring

/-- Mehler's formula for classical univariate Rogers--Szegő polynomials (`cimart.tex:1394-1399`):
$\sum_{n=0}^{\infty} \mathrm{h}_n(x \mid q) \mathrm{h}_n(y \mid q) \frac{t^n}{(q; q)_n} =
\frac{(x y t^2; q)_\infty}{(t, x t, y t, x y t; q)_\infty}$. -/
theorem mehler_rogersSzegoUnivar {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t x y : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hxt : ‖x * t‖ < 1) (hyt : ‖y * t‖ < 1)
    (hxyt : ‖x * y * t‖ < 1) :
    (∑' n : ℕ, rogersSzegoUnivar x q n * rogersSzegoUnivar y q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * y * t ^ 2) q /
        (TauCeti.qPochhammerInf t q * TauCeti.qPochhammerInf (x * t) q *
          TauCeti.qPochhammerInf (y * t) q * TauCeti.qPochhammerInf (x * y * t) q) := by
  have hm := mehler_rogersSzego (q := q) (t := t) (x := (1 : 𝕜)) (y := x) (z := (1 : 𝕜)) (w := y)
    hq (by simpa using ht) (by simpa [mul_comm] using hyt)
    (by simpa [mul_comm, mul_assoc] using hxyt) (by simpa [mul_comm] using hxt)
  simp only [rogersSzegoUnivar_eq_rogersSzego, hm, one_mul, mul_one, mul_comm t y, mul_comm t x]
  rw [show x * t * y = x * y * t by ring]; ring

/-- Mehler's formula for Cauchy polynomials (`cimart.tex:1407-1416`, `eqn_mehlerPP`):
$\sum_{n=0}^{\infty} \mathrm{P}_n(x, y) \mathrm{P}_n(z, w) \frac{t^n}{(q; q)_n} =
\frac{(t w x, t y z; q)_\infty}{(t x z; q)_\infty}
{}_1\phi_2\bigl(t x z; t x w, t y z; q, t y w\bigr)$. -/
theorem mehler_cauchyPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t x y z w : 𝕜} (hq : ‖q‖ < 1) (htxz : ‖t * x * z‖ < 1)
    (htxw : ∀ k : ℕ, t * x * w * q ^ k ≠ 1) (htyz : ∀ k : ℕ, t * y * z * q ^ k ≠ 1) :
    (∑' n : ℕ, cauchyPoly x y q n * cauchyPoly z w q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * w * x) q * TauCeti.qPochhammerInf (t * y * z) q /
          TauCeti.qPochhammerInf (t * x * z) q) *
        QCalculus.basicHypergeom ![t * x * z] ![t * x * w, t * y * z] q (t * y * w) := by
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := q) (v := q) (x := x) (y := -y)
    (z := z) (w := -w) hq (by rwa [mul_right_comm t z x]) hq.le (Or.inl hq)
    (Or.inl (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hq.le).trans_lt hq))
    (Or.inl hq)
  simp only [← cauchyPoly_eq_deformedHomogPoly] at hm
  rw [hm, QCalculus.basicHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show t * -w * x * q ^ k = -(t * x * w * q ^ k) by ring,
    show t * -y * z * q ^ k = -(t * y * z * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    QCalculus.deformedQExp_self_mid hq, qPochhammerInf_split_div hq htxw k,
    qPochhammerInf_split_div hq htyz k, show t * x * w = t * w * x by ring,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show ((1 : ℤ) + (2 : ℕ) - (1 : ℕ)) = (2 : ℤ) from rfl, zpow_two]
  rw [show (-1 : 𝕜) ^ k * q ^ k.choose 2 * ((-1) ^ k * q ^ k.choose 2) =
      ((-1 : 𝕜) ^ k) ^ 2 * q ^ (2 * k.choose 2) by rw [two_mul, pow_add]; ring,
    neg_one_pow_sq, one_mul, mul_pow q q, ← pow_add, ← two_mul,
    show t * z * x = t * x * z by ring, show t * -w * -y = t * y * w by ring]; ring

/-- Repaired Mehler's formula for homogeneous Stieltjes--Wigert polynomials (`cimart.tex:1418-1423`)
with $q^{2 k^2}$ and $(t w y)^k$. -/
theorem mehler_homogStieltjesWigert {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t x y z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1) :
    (∑' n : ℕ, homogStieltjesWigert x y q n * homogStieltjesWigert z w q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, q ^ (2 * k ^ 2) *
          ((TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) *
            (t * w * y) ^ k) *
          QCalculus.rogersRamanujanQExp q (t * y * z * q ^ (2 * k)) *
          QCalculus.rogersRamanujanQExp q (t * w * x * q ^ (2 * k)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := q ^ 2) (v := q ^ 2) (x := x)
    (y := q * y) (z := z) (w := q * w) hq htzx hq2.le (Or.inl hq2) (Or.inl (by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans_lt hq2))
    (Or.inl hq2)
  simp only [← homogStieltjesWigert_eq_deformedHomogPoly] at hm; rw [hm]; congr 1
  refine tsum_congr fun k ↦ ?_
  have hexp : q ^ (2 * k ^ 2) = (q ^ 2 * q ^ 2) ^ k.choose 2 * q ^ (2 * k) := by
    rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring, ← pow_mul, ← pow_add,
      show 4 * k.choose 2 + 2 * k = 2 * (2 * k.choose 2 + k) by ring, two_mul_choose_two_add]
  rw [show t * (q * w) * (q * y) = q ^ 2 * (t * w * y) by ring, mul_pow,
    show t * (q * w) * x * (q ^ 2) ^ k = q * (t * w * x * q ^ (2 * k)) by rw [← pow_mul]; ring,
    show t * (q * y) * z * (q ^ 2) ^ k = q * (t * y * z * q ^ (2 * k)) by rw [← pow_mul]; ring,
    ← QCalculus.rogersRamanujanQExp_def, ← QCalculus.rogersRamanujanQExp_def, hexp]; ring

/-- Disproof of `cimart.tex:1418-1423` ($q^{4 k^2}$ and $(t x y)^k$ instead of $q^{2 k^2}$ and
$(t w y)^k$) at $q = 1 / 4$, $t = 1 / 2$, $x = y = z = 1$, $w = 2$. -/
theorem mehler_homogStieltjesWigert_cimart_false :
    (∑' n : ℕ, homogStieltjesWigert (1 : ℝ) 1 (1 / 4) n *
        homogStieltjesWigert (1 : ℝ) 2 (1 / 4) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4))⁻¹ *
        ∑' k : ℕ, (1 / 4 : ℝ) ^ (4 * k ^ 2) *
          ((TauCeti.qPochhammer ((1 / 2 : ℝ) * 1 * 1) (1 / 4) k /
            TauCeti.qPochhammer (1 / 4) (1 / 4) k) * ((1 / 2 : ℝ) * 1 * 1) ^ k) *
          QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 2 : ℝ) * 1 * 1 * (1 / 4) ^ (2 * k)) *
          QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 2 : ℝ) * 2 * 1 * (1 / 4) ^ (2 * k)) := by
  have hrep := mehler_homogStieltjesWigert (q := (1 / 4 : ℝ)) (t := 1 / 2)
    (x := 1) (y := 1) (z := 1) (w := 2) (by norm_num) (by norm_num)
  simp only [mul_one, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hrep ⊢
  let A : ℕ → ℝ := fun k ↦ (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4) k /
      TauCeti.qPochhammer (1 / 4) (1 / 4) k) * QCalculus.rogersRamanujanQExp (1 / 4)
      ((1 / 2 : ℝ) * (1 / 4) ^ (2 * k)) * QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 4) ^ (2 * k))
  let C_A : ℝ := 3 / 2 * QCalculus.rogersRamanujanQExp (1 / 4 : ℝ) 1 ^ 2
  have hA : ∀ k : ℕ, 0 < A k ∧ A k ≤ C_A := fun k ↦ by
    have := qPochhammer_quarter_pos (a := 1 / 2) (by norm_num) k
    have := qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) k
    have : (1 / 4 : ℝ) ^ (2 * k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨he1, hr1⟩ := rogersRamanujanQExp_bounds_real (1 / 4) ((1 / 2 : ℝ) * (1 / 4) ^ (2 * k))
      (by norm_num) (by norm_num) (by positivity) (by linarith)
    obtain ⟨he2, hr2⟩ := rogersRamanujanQExp_bounds_real (1 / 4) ((1 / 4) ^ (2 * k))
      (by norm_num) (by norm_num) (by positivity) this
    have hqdiv := qPochhammer_div_self_le (a := 1 / 2) (q := (1 / 4 : ℝ))
      (by norm_num) le_rfl (by norm_num) (by norm_num) k
    have := he1.le.trans hr1; have := he2.le.trans hr2
    refine ⟨by dsimp [A]; positivity, ?_⟩; dsimp [A, C_A]; rw [sq, ← mul_assoc]; gcongr
  have hlt : (∑' k, (1 / 4 : ℝ) ^ (4 * k ^ 2) * (1 / 2 : ℝ) ^ k * A k) <
      ∑' k, (1 / 4 : ℝ) ^ (2 * k ^ 2) * A k := tsum_lt_tsum_of_nonneg_le_geom C_A (1 / 4)
    (by norm_num) (by norm_num) (fun k ↦ mul_nonneg (by positivity) (hA k).1.le)
    (fun k ↦ (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (show 2 * k ^ 2 ≤ 4 * k ^ 2 by nlinarith)) (pow_le_one₀ (by norm_num)
      (by norm_num)) (by positivity) (by positivity)) (hA k).1.le).trans_eq (by ring))
    (fun k ↦ (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ 2 * k ^ 2 by
      cases k <;> nlinarith)) (hA k).2 (hA k).1.le (by positivity)).trans_eq (by ring))
    1 (by have := (hA 1).1; norm_num; nlinarith)
  rw [hrep]; simp only [one_pow, one_mul, mul_one]
  have hr1 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (4 * k ^ 2) *
        (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4) k / TauCeti.qPochhammer (1 / 4) (1 / 4) k *
          (1 / 2 : ℝ) ^ k) *
        QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 2 : ℝ) * (1 / 4) ^ (2 * k)) *
        QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 4) ^ (2 * k))) =
      ∑' k : ℕ, (1 / 4 : ℝ) ^ (4 * k ^ 2) * (1 / 2 : ℝ) ^ k * A k :=
    tsum_congr fun k ↦ by dsimp [A]; ring
  have hr2 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (2 * k ^ 2) *
        (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4) k / TauCeti.qPochhammer (1 / 4) (1 / 4) k) *
        QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 2 : ℝ) * (1 / 4) ^ (2 * k)) *
        QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 4) ^ (2 * k))) =
      ∑' k : ℕ, (1 / 4 : ℝ) ^ (2 * k ^ 2) * A k :=
    tsum_congr fun k ↦ by dsimp [A]; ring
  rw [hr1, hr2]
  exact fun h ↦ hlt.ne (mul_left_cancel₀ (inv_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))) h).symm

/-- Repaired Mehler's formula for Exton polynomials (`cimart.tex:1425-1443`) with base
$\sqrt{q}$ in both ${}_1\phi_1$ factors. -/
theorem mehler_extonPoly {q t x y z w : ℂ} (hq : ‖q‖ < 1) (htxz : ‖t * x * z‖ < 1) :
    (∑' n : ℕ, extonPoly x y q n * extonPoly z w q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * x * z) q)⁻¹ *
        ∑' k : ℕ, q ^ (k.choose 2) *
          ((TauCeti.qPochhammer (t * x * z) q k / TauCeti.qPochhammer q q k) *
            (t * w * y) ^ k) *
          QCalculus.phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ))
            (-(t * x * w * (q ^ (1 / 2 : ℂ)) ^ k)) *
          QCalculus.phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ))
            (-(t * y * z * (q ^ (1 / 2 : ℂ)) ^ k)) := by
  let sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hsqq : ‖sqq‖ < 1 := norm_cpow_half_lt_one hq
  have hsqq2 : ‖sqq * sqq‖ < 1 := by rw [← sq, cpow_half_sq]; exact hq
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := sqq) (v := sqq) (x := x) (y := y)
    (z := z) (w := w) hq (by rwa [mul_right_comm t z x]) hsqq.le (Or.inl hsqq) (Or.inl hsqq2)
    (Or.inl hsqq)
  simp only [extonPoly_eq_deformedHomogPoly] at hm ⊢
  rw [hm, show t * z * x = t * x * z by ring]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [show sqq * sqq = sqq ^ 2 by ring, cpow_half_sq, ← QCalculus.extonQExp_def,
    ← QCalculus.extonQExp_def, extonQExp_eq_phi11_cimart, extonQExp_eq_phi11_cimart,
    show t * w * x * sqq ^ k = t * x * w * sqq ^ k by ring]; dsimp only [sqq]; ring

/-- Disproof of `cimart.tex:1425-1443` (base $q$ instead of $\sqrt{q}$ in both ${}_1\phi_1$
factors) at $q = 1 / 4$, $t = 1 / 2$, $x = y = z = w = 1$. -/
theorem mehler_extonPoly_cimart_false :
    (∑' n : ℕ, extonPoly (1 : ℂ) 1 (1 / 4) n * extonPoly (1 : ℂ) 1 (1 / 4) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * 1) (1 / 4))⁻¹ *
        ∑' k : ℕ, (1 / 4 : ℂ) ^ (k.choose 2) *
          ((TauCeti.qPochhammer ((1 / 2 : ℂ) * 1 * 1) (1 / 4) k /
            TauCeti.qPochhammer (1 / 4) (1 / 4) k) * ((1 / 2 : ℂ) * 1 * 1) ^ k) *
          QCalculus.phi11 0 (-((1 / 4 : ℂ) ^ (1 / 2 : ℂ))) (1 / 4)
            (-((1 / 2 : ℂ) * 1 * 1 * ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ k)) *
          QCalculus.phi11 0 (-((1 / 4 : ℂ) ^ (1 / 2 : ℂ))) (1 / 4)
            (-((1 / 2 : ℂ) * 1 * 1 * ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ k)) := by
  have hrep := mehler_extonPoly (q := (1 / 4 : ℂ)) (t := 1 / 2)
    (x := 1) (y := 1) (z := 1) (w := 1) (by norm_num) (by norm_num)
  simp only [mul_one] at hrep ⊢
  let φ_p k : ℝ := QCalculus.phi11 0 (-(1 / 2 : ℝ)) (1 / 4) (-((1 / 2 : ℝ) * (1 / 2) ^ k))
  let φ_r k : ℝ := QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) ((1 / 2 : ℝ) * (1 / 2) ^ k)
  have hp_ge (m : ℕ) : 1 ≤ TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 4) m := by
    induction m with
    | zero => simp
    | succ m ih => exact (TauCeti.qPochhammer_succ (-(1 / 2 : ℝ)) (1 / 4) m).symm ▸
      one_le_mul_of_one_le_of_one_le ih (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m])
  have hφ_cmp k : 1 ≤ φ_p k ∧ φ_p k < φ_r k := by
    let w : ℝ := (1 / 2 : ℝ) * (1 / 2) ^ k
    let tp m : ℝ := (1 / 4 : ℝ) ^ m.choose 2 * w ^ m /
      (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) m * TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 4) m)
    have hsum_p : φ_p k = ∑' m, tp m := by
      dsimp [φ_p]; rw [QCalculus.phi11_eq_tsum]; refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_zero_left, neg_pow w m]
      calc _ = ((-1 : ℝ) ^ m) ^ 2 * tp m := by dsimp [tp]; ring
        _ = tp m := by rw [neg_one_pow_sq, one_mul]
    have htp0 m : 0 ≤ tp m := by
      have := qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) m
      have := zero_le_one.trans (hp_ge m); dsimp [tp, w]; positivity
    have htp_le m : tp m ≤ QCalculus.deformedQExpTerm (1 / 4 : ℝ) (1 / 2) w m := by
      have h2 := qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) m
      have hp0 := zero_le_one.trans (hp_ge m); dsimp [tp]
      rw [QCalculus.deformedQExpTerm_def, mul_div_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (div_le_div_of_nonneg_left (by dsimp [w]; positivity) h2 (le_mul_of_one_le_right h2.le
          (hp_ge m))) (div_nonneg (by dsimp [w]; positivity) (mul_nonneg h2.le hp0)) (by positivity)
    have hsr := (QCalculus.summable_norm_deformedQExpTerm (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
      (u := (1 / 2 : ℝ)) (z := w) (Or.inl (by norm_num))).of_norm
    have hsp : Summable tp := Summable.of_nonneg_of_le htp0 htp_le hsr
    refine ⟨hsum_p.symm ▸ (hsp.le_tsum 0 fun m _ ↦ htp0 m).trans_eq' (by simp [tp]), ?_⟩
    rw [hsum_p]; dsimp [φ_r]; rw [QCalculus.deformedQExp_eq_tsum]
    exact hsp.tsum_lt_tsum (i := 1) htp_le (by
      have hw : 0 < w := by dsimp [w]; positivity
      dsimp [tp]; rw [QCalculus.deformedQExpTerm_def]; norm_num [TauCeti.qPochhammer_one]
      exact div_lt_div_of_pos_left hw (by norm_num) (by norm_num)) hsr
  let c k : ℝ := (1 / 4 : ℝ) ^ k.choose 2 *
    ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4) k / TauCeti.qPochhammer (1 / 4) (1 / 4) k) *
      (1 / 2 : ℝ) ^ k)
  have hc k : 0 < c k ∧ c k ≤ 3 / 2 * (1 / 2 : ℝ) ^ k := by
    have := qPochhammer_quarter_pos (a := 1 / 2) (by norm_num) k
    have := qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) k
    refine ⟨by dsimp [c]; positivity, (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
      (mul_le_mul_of_nonneg_right (qPochhammer_div_self_le (a := 1 / 2) (q := (1 / 4 : ℝ))
        (by norm_num) le_rfl (by norm_num) (by norm_num) k) (by positivity))
      (by positivity) (by norm_num)).trans_eq (one_mul _)⟩
  let C_φ : ℝ := 3 / 2 * QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) (1 / 2) ^ 2
  have hreal_sum_lt : (∑' k, c k * φ_p k * φ_p k) < ∑' k, c k * φ_r k * φ_r k :=
    tsum_lt_tsum_of_nonneg_le_geom C_φ (1 / 2) (by norm_num) (by norm_num)
      (fun k ↦ by have := (hφ_cmp k).1; have := (hc k).1; positivity)
      (fun k ↦ by
        obtain ⟨h1, h2⟩ := hφ_cmp k; have := (hc k).1; have : 0 ≤ φ_r k := (by linarith); gcongr)
      (fun k ↦ by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        obtain ⟨hφ0, hφ_le⟩ := deformedQExp_quarter_half_le ((1 / 2 : ℝ) * (1 / 2) ^ k)
          (by positivity) (by linarith)
        have := (hc k).2; have := (hc k).1; have := hφ0.le.trans hφ_le
        exact (show c k * φ_r k * φ_r k ≤ (3 / 2 * (1 / 2 : ℝ) ^ k) *
          QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) (1 / 2) *
            QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) (1 / 2) by gcongr).trans_eq
          (by dsimp [C_φ]; ring))
      0 (by
        obtain ⟨h1, h2⟩ := hφ_cmp 0; have := (hc 0).1
        exact mul_lt_mul' (mul_le_mul_of_nonneg_left h2.le this.le) h2 (by linarith)
          (mul_pos this (by linarith)))
  have hc_cast k : (1 / 4 : ℂ) ^ k.choose 2 * ((TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 4) k /
      TauCeti.qPochhammer (1 / 4) (1 / 4) k) * (1 / 2 : ℂ) ^ k) = ((c k : ℝ) : ℂ) := by
    dsimp [c]; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      ← qPochhammer_ofReal]; push_cast; rfl
  rw [hrep]
  exact ne_of_inv_qPochhammerInf_half_mul_lt (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun k ↦ by
      rw [hc_cast k, ← QCalculus.extonQExp_eq_phi11, QCalculus.extonQExp_def, cpow_half_one_quarter]
      have h1 := deformedQExp_ofReal (1 / 4) (1 / 2) ((1 / 2 : ℝ) * (1 / 2) ^ k)
      dsimp [φ_r]; push_cast at h1 ⊢; rw [h1])
    (fun k ↦ by
      rw [hc_cast k, cpow_half_one_quarter]
      have h1 := phi11_ofReal 0 (-(1 / 2 : ℝ)) (1 / 4) (-((1 / 2 : ℝ) * (1 / 2) ^ k))
      dsimp [φ_p]; push_cast at h1 ⊢; rw [h1]) hreal_sum_lt

/-- Mixed Mehler formula for $\mathrm{r}_n \mathrm{P}_n$ (`cimart.tex:1448-1457`). -/
theorem mehler_rogersSzego_cauchyPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q t x y z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1) (htzy : ‖t * z * y‖ < 1)
    (htwx : ∀ k : ℕ, t * w * x * q ^ k ≠ 1) :
    (∑' n : ℕ, QCalculus.rogersSzego n q x y * cauchyPoly z w q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * w * x) q /
          (TauCeti.qPochhammerInf (t * z * x) q * TauCeti.qPochhammerInf (t * z * y) q)) *
        QCalculus.phi11 (t * z * x) (t * w * x) q (t * w * y) := by
  have htyz : ‖t * y * z‖ < 1 := by rwa [mul_right_comm t y z]
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := 1) (v := q) (x := x) (y := y)
    (z := z) (w := -w) hq htzx norm_one.le (Or.inl hq) (Or.inl (by simpa using hq))
    (Or.inr ⟨norm_one.le, htyz⟩)
  simp only [deformedHomogPoly_one_mid, ← cauchyPoly_eq_deformedHomogPoly, one_mul, one_pow,
    mul_one] at hm
  rw [hm, ← tsum_qPochhammer_phi11 (t * z * x) (t * w * x) q (t * w * y), ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show t * (-w) * x * q ^ k = -(t * w * x * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    qPochhammerInf_split_div hq htwx k, QCalculus.deformedQExp_one_mid hq htyz,
    show t * (-w) * y = -(t * w * y) by ring, show t * y * z = t * z * y by ring]; ring

/-- Repaired mixed Mehler formula for $\mathrm{r}_n \mathrm{S}_n$ (`cimart.tex:1459-1471`) with
prefactor $(t y z, t z x; q)_\infty^{-1}$ and argument $t w y q^{2 n + 1}$ in ${}_1\phi_2$. -/
theorem mehler_rogersSzego_homogStieltjesWigert {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q t x y z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1)
    (htyz : ‖t * y * z‖ < 1) :
    (∑' n : ℕ, QCalculus.rogersSzego n q x y * homogStieltjesWigert z w q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * y * z) q * TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, q ^ (k ^ 2) *
          (TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) * (t * w * y) ^ k *
          QCalculus.rogersRamanujanQExp q (t * w * x * q ^ (2 * k)) ∧
    (TauCeti.qPochhammerInf (t * y * z) q * TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, q ^ (k ^ 2) *
          (TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) * (t * w * y) ^ k *
          QCalculus.rogersRamanujanQExp q (t * w * x * q ^ (2 * k)) =
      (TauCeti.qPochhammerInf (t * y * z) q * TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' n : ℕ, q ^ (n ^ 2) * ((t * w * x) ^ n / TauCeti.qPochhammer q q n) *
          QCalculus.basicHypergeom ![t * z * x] ![0, 0] q (t * w * y * q ^ (2 * n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1 : (∑' n : ℕ, QCalculus.rogersSzego n q x y * homogStieltjesWigert z w q n *
      (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * y * z) q * TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, q ^ (k ^ 2) * (TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) *
          (t * w * y) ^ k * QCalculus.rogersRamanujanQExp q (t * w * x * q ^ (2 * k)) := by
    have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := 1) (v := q ^ 2) (x := x) (y := y)
      (z := z) (w := q * w) hq htzx norm_one.le (Or.inl hq2) (Or.inl (by simpa using hq2))
      (Or.inr ⟨norm_one.le, htyz⟩)
    simp only [deformedHomogPoly_one_mid, ← homogStieltjesWigert_eq_deformedHomogPoly, one_mul,
      one_pow, mul_one, QCalculus.deformedQExp_one_mid hq htyz] at hm
    rw [hm, tsum_mul_right, mul_comm _ (TauCeti.qPochhammerInf (t * y * z) q)⁻¹, ← mul_assoc,
      ← mul_inv_rev]; congr 1; refine tsum_congr fun k ↦ ?_
    rw [show t * (q * w) * x * (q ^ 2) ^ k = q * (t * w * x * q ^ (2 * k)) by rw [← pow_mul]; ring,
      ← QCalculus.rogersRamanujanQExp_def, show t * (q * w) * y = q * (t * w * y) by ring, mul_pow,
      ← show (q ^ 2) ^ k.choose 2 * q ^ k = q ^ (k ^ 2) by
        rw [← pow_mul, ← pow_add, two_mul_choose_two_add]]; ring
  refine ⟨h1, ?_⟩; congr 1
  let G k n : 𝕜 := q ^ (k ^ 2) * (TauCeti.qPochhammer (t * z * x) q k /
    TauCeti.qPochhammer q q k) * (t * w * y) ^ k *
    (q ^ (n ^ 2) * ((t * w * x * q ^ (2 * k)) ^ n / TauCeti.qPochhammer q q n))
  have hG : Summable (Function.uncurry G) := by
    let C_q : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    refine Summable.of_norm_bounded (((summable_norm_mul_choose_two (z := q * (t * w * y)) hq
      (Or.inl hq2)).mul_of_nonneg (summable_norm_mul_choose_two (z := q * (t * w * x)) hq
      (Or.inl hq2)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
      (C_q ^ 2 * Real.exp (‖t * z * x‖ / (1 - ‖q‖)))) fun ⟨k, n⟩ ↦ ?_
    have hpow m : ‖q‖ ^ (m ^ 2) = ‖q ^ 2‖ ^ m.choose 2 * ‖q‖ ^ m := by
      rw [← two_mul_choose_two_add m, pow_add, norm_pow, ← pow_mul]
    have hqkn : ‖q ^ (2 * k)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le)
    have hn_le : ‖q‖ ^ (n ^ 2) * ‖t * w * x * q ^ (2 * k)‖ ^ n ≤
        ‖q ^ 2‖ ^ n.choose 2 * ‖q * (t * w * x)‖ ^ n := by
      rw [hpow n, norm_mul (t * w * x), mul_pow, norm_mul q, mul_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqkn (by positivity))
        (by positivity)).trans_eq (by ring)
    have hprod : ‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ C_q ^ 2 :=
      (mul_le_mul (norm_inv_qPochhammer_self_le hq k) (norm_inv_qPochhammer_self_le hq n)
        (norm_nonneg _) (by positivity)).trans_eq (sq C_q).symm
    have hp := QCalculus.norm_qPochhammer_le_exp (t * z * x) hq k
    dsimp only [Function.uncurry_def]
    rw [show ‖G k n‖ = (‖(TauCeti.qPochhammer q q k)⁻¹‖ * ‖(TauCeti.qPochhammer q q n)⁻¹‖ *
        ‖TauCeti.qPochhammer (t * z * x) q k‖) * ((‖q‖ ^ (k ^ 2) * ‖t * w * y‖ ^ k) *
        (‖q‖ ^ (n ^ 2) * ‖t * w * x * q ^ (2 * k)‖ ^ n)) by
      simp only [G, norm_mul, norm_pow, div_eq_mul_inv]; ring,
      show ‖q‖ ^ (k ^ 2) * ‖t * w * y‖ ^ k = ‖q ^ 2‖ ^ k.choose 2 * ‖q * (t * w * y)‖ ^ k by
        rw [hpow k, norm_mul q, mul_pow]; ring]; gcongr
  rw [show (∑' k : ℕ, q ^ (k ^ 2) * (TauCeti.qPochhammer (t * z * x) q k /
      TauCeti.qPochhammer q q k) * (t * w * y) ^ k * QCalculus.rogersRamanujanQExp q
      (t * w * x * q ^ (2 * k))) = ∑' k, ∑' n, G k n from tsum_congr fun k ↦ by
        rw [QCalculus.rogersRamanujanQExp_eq_tsum, ← tsum_mul_left], ← Summable.tsum_comm hG]
  refine tsum_congr fun n ↦ ?_; rw [QCalculus.basicHypergeom_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (2 : ℕ) - (1 : ℕ)) = (2 : ℤ) from rfl, zpow_two]
  dsimp only [G]
  rw [show (-1 : 𝕜) ^ k * q ^ k.choose 2 * ((-1) ^ k * q ^ k.choose 2) =
      ((-1 : 𝕜) ^ k) ^ 2 * (q ^ k.choose 2) ^ 2 by ring, neg_one_pow_sq, one_mul,
    mul_pow (t * w * x) (q ^ (2 * k)), show (q ^ (2 * k)) ^ n = (q ^ (2 * n)) ^ k by
      rw [← pow_mul, ← pow_mul, show 2 * k * n = 2 * n * k by ring],
    mul_pow (t * w * y) (q ^ (2 * n + 1)), pow_add q (2 * n) 1, pow_one, mul_pow (q ^ (2 * n)),
    ← show (q ^ k.choose 2) ^ 2 * q ^ k = q ^ (k ^ 2) by
      rw [← pow_mul, mul_comm _ 2, ← pow_add, two_mul_choose_two_add]]; ring

private lemma rogersSzego_stieltjes_bad_gap :
    let pref_g := (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4) *
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * (1 / 2)) (1 / 4))⁻¹
    let pref_b := (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4) *
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4))⁻¹
    let S_g := ∑' n : ℕ, (1 / 4 : ℝ) ^ (n ^ 2) * (((1 / 2 : ℝ) * 1 * (1 / 2)) ^ n /
      TauCeti.qPochhammer (1 / 4) (1 / 4) n) * QCalculus.basicHypergeom ![((1 / 2 : ℝ) * 1 *
      (1 / 2))] ![0, 0] (1 / 4) ((1 / 2 : ℝ) * 1 * 1 * (1 / 4) ^ (2 * n + 1))
    let S_b := ∑' n : ℕ, (1 / 4 : ℝ) ^ (n ^ 2) * (((1 / 2 : ℝ) * 1 * (1 / 2)) ^ n /
      TauCeti.qPochhammer (1 / 4) (1 / 4) n) * QCalculus.basicHypergeom ![((1 / 2 : ℝ) * 1 *
      (1 / 2))] ![0, 0] (1 / 4) ((1 / 2 : ℝ) * 1 * 1 * (1 / 4 : ℝ) ^ ((2 * (n : ℤ) - 1)))
    0 < pref_g ∧ pref_g < pref_b ∧ 0 < S_g ∧ S_g < S_b := by
  dsimp only; simp only [mul_one, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  have hp1 := qPochhammerInf_pos_real (c := (1 / 2 : ℝ)) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp2 := qPochhammerInf_pos_real (c := (1 / 4 : ℝ)) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hge : (2 / 3 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num : ‖(1 / 4 : ℝ)‖ < 1) (1 / 4 : ℝ))
      (Filter.Eventually.of_forall (qPochhammer_self_ge_two_thirds (by norm_num) le_rfl))
  have hle : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) ≤ 1 / 2 := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift (by norm_num) (1 / 2 : ℝ)]
    linarith [le_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
      (1 / 2 * (1 / 4 : ℝ))) (Filter.Eventually.of_forall
        (qPochhammer_le_one_real (by norm_num) (by norm_num) (by norm_num) (by norm_num)))]
  have hpref_lt : (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) *
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4))⁻¹ < (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) *
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4))⁻¹ :=
    inv_strictAnti₀ (mul_pos hp1 hp1) (mul_lt_mul_of_pos_left (hle.trans_lt (by linarith)) hp1)
  let φ_g n : ℝ :=
    QCalculus.basicHypergeom ![1 / 4] ![0, 0] (1 / 4) ((1 / 2 : ℝ) * (1 / 4) ^ (2 * n + 1))
  let φ_b n : ℝ := QCalculus.basicHypergeom ![1 / 4] ![0, 0] (1 / 4)
    ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 * (n : ℤ) - 1))
  have hs_phi z : Summable (QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![0, 0] (1 / 4) z) :=
    QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 2) (by norm_num) ![1 / 4]
      (by norm_num) (fun j k ↦ by fin_cases j <;> simp) z
  have hterm z k : QCalculus.basicHypergeomTerm ![(1 / 4 : ℝ)] ![0, 0] (1 / 4) z k =
      (1 / 4 : ℝ) ^ (2 * k.choose 2) * z ^ k := by
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (2 : ℕ) - (1 : ℕ)) = (2 : ℤ) from rfl, zpow_two]
    rw [div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (by norm_num) k), one_mul,
      show (-1 : ℝ) ^ k * (1 / 4) ^ k.choose 2 * ((-1) ^ k * (1 / 4) ^ k.choose 2) * z ^ k =
        ((-1 : ℝ) ^ k) ^ 2 * ((1 / 4 : ℝ) ^ k.choose 2) ^ 2 * z ^ k by ring,
      neg_one_pow_sq, one_mul, ← pow_mul, mul_comm _ 2]
  have hφ_cmp n : 1 ≤ φ_g n ∧ φ_g n < φ_b n ∧ φ_b n ≤ φ_b 0 := by
    have hz1 : (1 / 2 : ℝ) * (1 / 4) ^ (2 * n + 1) <
        1 / 2 * (1 / 4 : ℝ) ^ (2 * (n : ℤ) - 1) := by
      rw [← zpow_natCast]
      linarith [zpow_lt_zpow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        (show ((2 * n + 1 : ℕ) : ℤ) > 2 * (n : ℤ) - 1 by omega)]
    have hz2 : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 * (n : ℤ) - 1) ≤
        1 / 2 * (1 / 4 : ℝ) ^ (2 * (0 : ℤ) - 1) := by
      linarith [zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        (show 2 * (0 : ℤ) - 1 ≤ 2 * (n : ℤ) - 1 by omega)]
    dsimp only [φ_g, φ_b]; simp only [QCalculus.basicHypergeom_def]
    refine ⟨((hs_phi _).le_tsum 0 fun k _ ↦ by rw [hterm]; positivity).trans_eq'
        (by simp [QCalculus.basicHypergeomTerm_def]),
      (hs_phi _).tsum_lt_tsum (i := 1) (fun k ↦ by rw [hterm, hterm]; gcongr)
        (by rw [hterm, hterm]; simpa using hz1) (hs_phi _),
      (hs_phi _).tsum_le_tsum (fun k ↦ by rw [hterm, hterm]; gcongr) (hs_phi _)⟩
  let w_n n : ℝ :=
    (1 / 4 : ℝ) ^ (n ^ 2) * ((1 / 4 : ℝ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)
  have hw n : 0 < w_n n ∧ w_n n * φ_b n ≤ (3 / 2 * φ_b 0) * (1 / 4 : ℝ) ^ n := by
    have := qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) n
    have : (1 / 4 : ℝ) ^ (n ^ 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := qPochhammer_quarter_inv_le n; have := (hφ_cmp n).2.2
    have : 0 ≤ φ_b n := by linarith [(hφ_cmp n).1, (hφ_cmp n).2.1]
    exact ⟨by dsimp [w_n]; positivity, (show w_n n * φ_b n ≤ 1 * ((1 / 4 : ℝ) ^ n * (3 / 2)) *
      φ_b 0 by dsimp [w_n]; rw [div_eq_mul_inv _ (TauCeti.qPochhammer _ _ _)]; gcongr).trans_eq
      (by ring)⟩
  have hsg : Summable fun n : ℕ ↦ w_n n * φ_g n := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (hw n).1.le (by linarith [(hφ_cmp n).1]))
    (fun n ↦ (mul_le_mul_of_nonneg_left (hφ_cmp n).2.1.le (hw n).1.le).trans (hw n).2)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _)
  have hS_pos : 0 < ∑' n : ℕ, w_n n * φ_g n := (zero_lt_one.trans_le
    (show (1 : ℝ) ≤ w_n 0 * φ_g 0 by have := (hφ_cmp 0).1; dsimp [w_n]; simp; linarith)).trans_le
    (hsg.le_tsum 0 fun n _ ↦ mul_nonneg (hw n).1.le (by linarith [(hφ_cmp n).1]))
  exact ⟨inv_pos.mpr (mul_pos hp1 hp2), hpref_lt, hS_pos, tsum_lt_tsum_of_nonneg_le_geom
    (3 / 2 * φ_b 0) (1 / 4) (by norm_num) (by norm_num)
    (fun n ↦ mul_nonneg (hw n).1.le (by linarith [(hφ_cmp n).1]))
    (fun n ↦ mul_le_mul_of_nonneg_left (hφ_cmp n).2.1.le (hw n).1.le) (fun n ↦ (hw n).2) 0
    (mul_lt_mul_of_pos_left (hφ_cmp 0).2.1 (hw 0).1)⟩

/-- Disproof of the $q^{2 n - 1}$ exponent in `cimart.tex:1469` even with the repaired prefactor
$(t y z, t z x; q)_\infty^{-1}$ at $q = 1 / 4, t = 1 / 2, x = 1 / 2, y = z = w = 1$. -/
theorem mehler_rogersSzego_homogStieltjesWigert_cimart_exp_false :
    (∑' n : ℕ, QCalculus.rogersSzego n (1 / 4 : ℝ) (1 / 2) 1 *
        homogStieltjesWigert (1 : ℝ) 1 (1 / 4) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * (1 / 2)) (1 / 4))⁻¹ *
        ∑' n : ℕ, (1 / 4 : ℝ) ^ (n ^ 2) *
          (((1 / 2 : ℝ) * 1 * (1 / 2)) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n) *
          QCalculus.basicHypergeom ![((1 / 2 : ℝ) * 1 * (1 / 2))] ![0, 0] (1 / 4)
            ((1 / 2 : ℝ) * 1 * 1 * (1 / 4 : ℝ) ^ ((2 * (n : ℤ) - 1))) := by
  have hrep := mehler_rogersSzego_homogStieltjesWigert (q := (1 / 4 : ℝ)) (t := 1 / 2)
    (x := 1 / 2) (y := 1) (z := 1) (w := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hpref_pos, _, _, hS_lt⟩ := rogersSzego_stieltjes_bad_gap
  rw [hrep.1.trans hrep.2]; exact ne_of_lt (mul_lt_mul_of_pos_left hS_lt hpref_pos)

/-- Disproof of `cimart.tex:1463-1470` (both equalities with $(t y z, t z w; q)_\infty^{-1}$ and
$q^{2 n - 1}$) at $q = 1 / 4, t = 1 / 2, x = 1 / 2, y = z = w = 1$. -/
theorem mehler_rogersSzego_homogStieltjesWigert_cimart_false :
    (∑' n : ℕ, QCalculus.rogersSzego n (1 / 4 : ℝ) (1 / 2) 1 *
        homogStieltjesWigert (1 : ℝ) 1 (1 / 4) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4))⁻¹ *
        ∑' k : ℕ, (1 / 4 : ℝ) ^ (k ^ 2) *
          (TauCeti.qPochhammer ((1 / 2 : ℝ) * 1 * (1 / 2)) (1 / 4) k /
            TauCeti.qPochhammer (1 / 4) (1 / 4) k) * ((1 / 2 : ℝ) * 1 * 1) ^ k *
          QCalculus.rogersRamanujanQExp (1 / 4) ((1 / 2 : ℝ) * 1 * (1 / 2) * (1 / 4) ^ (2 * k)) ∧
    (∑' n : ℕ, QCalculus.rogersSzego n (1 / 4 : ℝ) (1 / 2) 1 *
        homogStieltjesWigert (1 : ℝ) 1 (1 / 4) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) * 1 * 1) (1 / 4))⁻¹ *
        ∑' n : ℕ, (1 / 4 : ℝ) ^ (n ^ 2) *
          (((1 / 2 : ℝ) * 1 * (1 / 2)) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n) *
          QCalculus.basicHypergeom ![((1 / 2 : ℝ) * 1 * (1 / 2))] ![0, 0] (1 / 4)
            ((1 / 2 : ℝ) * 1 * 1 * (1 / 4 : ℝ) ^ (2 * (n : ℤ) - 1)) := by
  have hrep := mehler_rogersSzego_homogStieltjesWigert (q := (1 / 4 : ℝ)) (t := 1 / 2)
    (x := 1 / 2) (y := 1) (z := 1) (w := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hpref_pos, hpref_lt, hSg_pos, hS_lt⟩ := rogersSzego_stieltjes_bad_gap
  have hSk_eq := mul_left_cancel₀ hpref_pos.ne' hrep.2; rw [hrep.1.trans hrep.2]
  exact ⟨by rw [hSk_eq]; exact ne_of_lt (mul_lt_mul_of_pos_right hpref_lt hSg_pos), ne_of_lt
    ((mul_lt_mul_of_pos_left hS_lt hpref_pos).trans
      (mul_lt_mul_of_pos_right hpref_lt (by linarith)))⟩

/-- Mixed Mehler formula for $\mathrm{r}_n \mathrm{E}_n$ (`cimart.tex:1473-1483`). -/
theorem mehler_rogersSzego_extonPoly {q t x y z w : ℂ} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1)
    (htyz : ‖t * y * z‖ < 1) :
    (∑' n : ℕ, QCalculus.rogersSzego n q x y * extonPoly z w q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * y * z) q * TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          (TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) * (t * w * y) ^ k *
          QCalculus.phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ))
            (-(t * w * x * (q ^ (1 / 2 : ℂ)) ^ k)) := by
  let sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hsqq : ‖sqq‖ < 1 := norm_cpow_half_lt_one hq
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := 1) (v := sqq) (x := x) (y := y)
    (z := z) (w := w) hq htzx norm_one.le (Or.inl hsqq) (Or.inl (by simpa using hsqq))
    (Or.inr ⟨norm_one.le, htyz⟩)
  dsimp only [sqq] at hm
  simp only [deformedHomogPoly_one_mid, ← extonPoly_eq_deformedHomogPoly, one_mul, one_pow,
    mul_one, QCalculus.deformedQExp_one_mid hq htyz] at hm
  rw [hm, tsum_mul_right, mul_comm _ (TauCeti.qPochhammerInf (t * y * z) q)⁻¹, ← mul_assoc,
    ← mul_inv_rev]; congr 1
  exact tsum_congr fun k ↦ by rw [← QCalculus.extonQExp_def, extonQExp_eq_phi11_cimart]; ring

/-- Mixed Mehler formula for $\mathrm{S}_n \mathrm{P}_n$ (`cimart.tex:1485-1490`). -/
theorem mehler_homogStieltjesWigert_cauchyPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q t x y z w : 𝕜} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1)
    (htwx : ∀ k : ℕ, t * w * x * q ^ k ≠ 1) :
    (∑' n : ℕ, homogStieltjesWigert x y q n * cauchyPoly z w q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * w * x) q / TauCeti.qPochhammerInf (t * z * x) q) *
        ∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ ((3 * k ^ 2 - k) / 2) *
          (TauCeti.qPochhammer (t * z * x) q k /
            (TauCeti.qPochhammer (t * w * x) q k * TauCeti.qPochhammer q q k)) *
          (t * w * y) ^ k * QCalculus.rogersRamanujanQExp q (t * y * z * q ^ (2 * k)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq3 : ‖q ^ 2 * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans_lt hq
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := q ^ 2) (v := q) (x := x)
    (y := q * y) (z := z) (w := -w) hq htzx hq2.le (Or.inl hq) (Or.inl hq3) (Or.inl hq2)
  simp only [← homogStieltjesWigert_eq_deformedHomogPoly, ← cauchyPoly_eq_deformedHomogPoly] at hm
  rw [hm, ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  have hexp : (q ^ 2 * q) ^ k.choose 2 * q ^ k = q ^ ((3 * k ^ 2 - k) / 2) := by
    rw [show q ^ 2 * q = q ^ 3 by ring, ← pow_mul, ← pow_add, three_mul_choose_two_add]
  rw [show t * (-w) * x * q ^ k = -(t * w * x * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    qPochhammerInf_split_div hq htwx k,
    show t * (q * y) * z * (q ^ 2) ^ k = q * (t * y * z * q ^ (2 * k)) by rw [← pow_mul]; ring,
    ← QCalculus.rogersRamanujanQExp_def, show t * (-w) * (q * y) = (-1) * q * (t * w * y) by ring,
    mul_pow ((-1 : 𝕜) * q) (t * w * y), mul_pow (-1 : 𝕜) q, ← hexp]; ring

/-- Repaired mixed Mehler formula for $\mathrm{S}_n \mathrm{E}_n$ (`cimart.tex:1491-1496`) with
exponent $q^{(5 k^2 - k) / 4}$ instead of $q^{(5 k^2 - k) / 2}$. -/
theorem mehler_homogStieltjesWigert_extonPoly {q t x y z w : ℂ} (hq : ‖q‖ < 1)
    (htzx : ‖t * z * x‖ < 1) :
    (∑' n : ℕ, homogStieltjesWigert x y q n * extonPoly z w q n *
        (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * z * x) q)⁻¹ *
        ∑' k : ℕ, q ^ (((5 * k ^ 2 - k : ℕ) : ℂ) / 4) *
          ((t * w * y) ^ k * TauCeti.qPochhammer (t * z * x) q k / TauCeti.qPochhammer q q k) *
          QCalculus.extonQExp q (t * w * x * (q ^ (1 / 2 : ℂ)) ^ k) *
          QCalculus.rogersRamanujanQExp q (t * y * z * q ^ (2 * k)) := by
  let sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hsqq : ‖sqq‖ < 1 := norm_cpow_half_lt_one hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq2s : ‖q ^ 2 * sqq‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans_lt hsqq
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := q ^ 2) (v := sqq) (x := x)
    (y := q * y) (z := z) (w := w) hq htzx hq2.le (Or.inl hsqq) (Or.inl hq2s) (Or.inl hq2)
  dsimp only [sqq] at hm
  simp only [← homogStieltjesWigert_eq_deformedHomogPoly, ← extonPoly_eq_deformedHomogPoly] at hm
  rw [hm]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [← QCalculus.extonQExp_def,
    show t * (q * y) * z * (q ^ 2) ^ k = q * (t * y * z * q ^ (2 * k)) by rw [← pow_mul]; ring,
    ← QCalculus.rogersRamanujanQExp_def, mul_pow (q ^ 2) (q ^ (1 / 2 : ℂ)),
    show t * w * (q * y) = q * (t * w * y) by ring, mul_pow q (t * w * y),
    ← stieltjes_exton_qpow q k, ← show (q ^ 2) ^ k.choose 2 * q ^ k = q ^ (k ^ 2) by
      rw [← pow_mul, ← pow_add, two_mul_choose_two_add]]; ring

/-- Disproof of `cimart.tex:1491-1496` ($q^{(5 k^2 - k) / 2}$ instead of $q^{(5 k^2 - k) / 4}$)
at $q = 1 / 16$, $t = 1 / 2$, $x = y = z = w = 1$. -/
theorem mehler_homogStieltjesWigert_extonPoly_cimart_false :
    (∑' n : ℕ, homogStieltjesWigert (1 : ℂ) 1 (1 / 16) n * extonPoly (1 : ℂ) 1 (1 / 16) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 16) (1 / 16) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * 1) (1 / 16))⁻¹ *
        ∑' k : ℕ, (1 / 16 : ℂ) ^ ((5 * k ^ 2 - k) / 2) *
          (((1 / 2 : ℂ) * 1 * 1) ^ k * TauCeti.qPochhammer ((1 / 2 : ℂ) * 1 * 1) (1 / 16) k /
            TauCeti.qPochhammer (1 / 16) (1 / 16) k) *
          QCalculus.extonQExp (1 / 16) ((1 / 2 : ℂ) * 1 * 1 * ((1 / 16 : ℂ) ^ (1 / 2 : ℂ)) ^ k) *
          QCalculus.rogersRamanujanQExp (1 / 16)
            ((1 / 2 : ℂ) * 1 * 1 * (1 / 16 : ℂ) ^ (2 * k)) := by
  have hrep := mehler_homogStieltjesWigert_extonPoly (q := (1 / 16 : ℂ)) (t := 1 / 2)
    (x := 1) (y := 1) (z := 1) (w := 1) (by norm_num) (by norm_num)
  simp only [mul_one] at hrep ⊢
  let A k : ℝ := ((1 / 2 : ℝ) ^ k * TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 16) k /
      TauCeti.qPochhammer (1 / 16) (1 / 16) k) * QCalculus.deformedQExp (1 / 16 : ℝ) (1 / 4)
      ((1 / 2 : ℝ) * (1 / 4) ^ k) * QCalculus.rogersRamanujanQExp (1 / 16)
      ((1 / 2 : ℝ) * (1 / 16) ^ (2 * k))
  let C_A : ℝ := 3 / 2 * QCalculus.deformedQExp (1 / 16 : ℝ) (1 / 4) (1 / 2) *
    QCalculus.rogersRamanujanQExp (1 / 16 : ℝ) 1
  have hA k : 0 < A k ∧ A k ≤ C_A * (1 / 2 : ℝ) ^ k := by
    have := TauCeti.qPochhammer_pos (a := 1 / 2) (q := (1 / 16 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) k
    have := TauCeti.qPochhammer_pos (a := 1 / 16) (q := (1 / 16 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) k
    have h4 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨he1, hr1⟩ := deformedQExp_bounds_real (q := 1 / 16) (u := 1 / 4) (a := 1 / 2)
      (b := (1 / 2 : ℝ) * (1 / 4) ^ k) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)) (by positivity) (by linarith)
    have h16 : (1 / 16 : ℝ) ^ (2 * k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨he2, hr2⟩ := rogersRamanujanQExp_bounds_real (1 / 16)
      ((1 / 2 : ℝ) * (1 / 16) ^ (2 * k)) (by norm_num) (by norm_num) (by positivity) (by linarith)
    have h1 := qPochhammer_div_self_le (a := 1 / 2) (q := (1 / 16 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    have := he1.le.trans hr1
    refine ⟨by dsimp [A]; positivity, (show A k ≤ (1 / 2 : ℝ) ^ k * (3 / 2) *
      QCalculus.deformedQExp (1 / 16 : ℝ) (1 / 4) (1 / 2) *
      QCalculus.rogersRamanujanQExp (1 / 16 : ℝ) 1 by
      dsimp [A]; rw [mul_div_assoc]; gcongr).trans_eq (by dsimp [C_A]; ring)⟩
  have hlt : (∑' k, (1 / 4 : ℝ) ^ (5 * k ^ 2 - k) * A k) <
      ∑' k, (1 / 2 : ℝ) ^ (5 * k ^ 2 - k) * A k := tsum_lt_tsum_of_nonneg_le_geom C_A (1 / 2)
    (by norm_num) (by norm_num) (fun k ↦ mul_nonneg (by positivity) (hA k).1.le)
    (fun k ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (hA k).1.le)
    (fun k ↦ (mul_le_mul (pow_le_one₀ (n := 5 * k ^ 2 - k) (by norm_num) (by norm_num)) (hA k).2
      (hA k).1.le zero_le_one).trans_eq (one_mul _)) 1 (by have := (hA 1).1; norm_num; nlinarith)
  have hA_cast k : ((1 / 2 : ℂ) ^ k * TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 16) k /
      TauCeti.qPochhammer (1 / 16) (1 / 16) k) * QCalculus.extonQExp (1 / 16)
      ((1 / 2 : ℂ) * ((1 / 16 : ℂ) ^ (1 / 2 : ℂ)) ^ k) * QCalculus.rogersRamanujanQExp (1 / 16)
      ((1 / 2 : ℂ) * (1 / 16 : ℂ) ^ (2 * k)) = ((A k : ℝ) : ℂ) := by
    rw [QCalculus.extonQExp_def, show ((1 / 16 : ℂ) ^ (1 / 2 : ℂ)) = 1 / 4 by
      simpa using ofReal_cpow_inv_nat 2 (by norm_num) (1 / 16) (1 / 4) (by norm_num) (by norm_num)]
    have h1 := deformedQExp_ofReal (1 / 16) (1 / 4) ((1 / 2 : ℝ) * (1 / 4) ^ k)
    have h2 := deformedQExp_ofReal (1 / 16) ((1 / 16 : ℝ) ^ 2)
      (1 / 16 * ((1 / 2 : ℝ) * (1 / 16) ^ (2 * k)))
    dsimp [A]; rw [QCalculus.rogersRamanujanQExp_def, QCalculus.rogersRamanujanQExp_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      ← qPochhammer_ofReal]; push_cast at h1 h2 ⊢; rw [h1, h2]
  rw [hrep]
  exact ne_of_inv_qPochhammerInf_half_mul_lt (q := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (fun k ↦ by
      rw [mul_assoc ((1 / 16 : ℂ) ^ _), mul_assoc ((1 / 16 : ℂ) ^ _), hA_cast k,
        show (1 / 16 : ℂ) ^ (((5 * k ^ 2 - k : ℕ) : ℂ) / 4) =
          (((1 / 2 : ℝ) ^ (5 * k ^ 2 - k) : ℝ) : ℂ) by
          rw [(show (((5 * k ^ 2 - k : ℕ) : ℂ) / 4) = (1 / 4 : ℂ) * ((5 * k ^ 2 - k : ℕ) : ℂ) by
            ring), Complex.cpow_mul_nat, show ((1 / 16 : ℂ) ^ (1 / 4 : ℂ)) = 1 / 2 by
            simpa using ofReal_cpow_inv_nat 4 (by norm_num) (1 / 16) (1 / 2) (by norm_num)
              (by norm_num)]; push_cast; rfl]; push_cast; rfl)
    (fun k ↦ by
      have ⟨m, hm⟩ : 2 ∣ 5 * k ^ 2 - k := by have := two_mul_choose_two_add k; omega
      rw [mul_assoc ((1 / 16 : ℂ) ^ _), mul_assoc ((1 / 16 : ℂ) ^ _), hA_cast k, hm,
        Nat.mul_div_cancel_left _ two_pos, show (1 / 16 : ℂ) = (1 / 4 : ℂ) ^ 2 by norm_num,
        ← pow_mul]; push_cast; rfl) hlt

/-- Repaired mixed Mehler formula for $\mathrm{E}_n \mathrm{P}_n$ (`cimart.tex:1498-1503`) with the
missing $(-1)^k$ factor restored. -/
theorem mehler_extonPoly_cauchyPoly {q t x y z w : ℂ} (hq : ‖q‖ < 1) (htzx : ‖t * z * x‖ < 1)
    (htwx : ∀ k : ℕ, t * w * x * q ^ k ≠ 1) :
    (∑' n : ℕ, extonPoly x y q n * cauchyPoly z w q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (t * w * x) q / TauCeti.qPochhammerInf (t * z * x) q) *
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ ((3 : ℂ) / 2 * (k.choose 2 : ℂ)) *
          (TauCeti.qPochhammer (t * z * x) q k /
            (TauCeti.qPochhammer (t * w * x) q k * TauCeti.qPochhammer q q k)) *
          (t * w * y) ^ k * QCalculus.extonQExp q (t * y * z * (q ^ (1 / 2 : ℂ)) ^ k) := by
  let sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hsqq : ‖sqq‖ < 1 := norm_cpow_half_lt_one hq
  have hsqq_q : ‖sqq * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hsqq.le).trans_lt hq
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := sqq) (v := q) (x := x) (y := y)
    (z := z) (w := -w) hq htzx hsqq.le (Or.inl hq) (Or.inl hsqq_q) (Or.inl hsqq)
  dsimp only [sqq] at hm
  simp only [← extonPoly_eq_deformedHomogPoly, ← cauchyPoly_eq_deformedHomogPoly] at hm
  rw [hm, ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  rw [show t * (-w) * x * q ^ k = -(t * w * x * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    qPochhammerInf_split_div hq htwx k, ← QCalculus.extonQExp_def,
    show q ^ (1 / 2 : ℂ) * q = q * q ^ (1 / 2 : ℂ) by ring, q_mul_sqq_pow_choose_two,
    show t * (-w) * y = (-1) * (t * w * y) by ring, mul_pow]; ring

/-- Disproof of `cimart.tex:1498-1503` (missing $(-1)^k$ sign) at $q = 1 / 4$, $t = 1 / 2$,
$x = y = z = w = 1$. -/
theorem mehler_extonPoly_cauchyPoly_cimart_false :
    (∑' n : ℕ, extonPoly (1 : ℂ) 1 (1 / 4) n * cauchyPoly (1 : ℂ) 1 (1 / 4) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * 1) (1 / 4) /
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * 1) (1 / 4)) *
        ∑' k : ℕ, (1 / 4 : ℂ) ^ ((3 : ℂ) / 2 * (k.choose 2 : ℂ)) *
          (TauCeti.qPochhammer ((1 / 2 : ℂ) * 1 * 1) (1 / 4) k /
            (TauCeti.qPochhammer ((1 / 2 : ℂ) * 1 * 1) (1 / 4) k *
              TauCeti.qPochhammer (1 / 4) (1 / 4) k)) *
          ((1 / 2 : ℂ) * 1 * 1) ^ k *
          QCalculus.extonQExp (1 / 4) ((1 / 2 : ℂ) * 1 * 1 * ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ k) := by
  have hrep := mehler_extonPoly_cauchyPoly (q := (1 / 4 : ℂ)) (t := 1 / 2)
    (x := 1) (y := 1) (z := 1) (w := 1) (by norm_num) (by norm_num) fun k h ↦ by
    have hlt := norm_pow_mul_lt_one (q := (1 / 4 : ℂ)) (c := 1 / 2) (by norm_num) (by norm_num) k
    simp only [mul_one] at h; rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  simp only [mul_one] at hrep ⊢
  let c k : ℝ := (1 / 4 : ℝ) ^ ((3 : ℝ) / 2 * (k.choose 2 : ℝ)) *
    (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k)⁻¹ * (1 / 2 : ℝ) ^ k *
    QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) ((1 / 2 : ℝ) * (1 / 2) ^ k)
  have hc k : 0 < c k ∧ c k ≤ 3 / 2 * QCalculus.deformedQExp (1 / 4 : ℝ) (1 / 2) (1 / 2) *
      (1 / 2 : ℝ) ^ k := by
    have := qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) k
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨he0, hde⟩ := deformedQExp_quarter_half_le ((1 / 2 : ℝ) * (1 / 2) ^ k)
      (by positivity) (by linarith)
    exact ⟨by dsimp [c]; positivity, (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
      (qPochhammer_quarter_inv_le k) (by positivity) zero_le_one) (by positivity)) hde he0.le
      (by positivity)).trans_eq (by ring)⟩
  have hsc : Summable c := Summable.of_nonneg_of_le (fun k ↦ (hc k).1.le) (fun k ↦ (hc k).2)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _)
  have hreal_lt := (summable_alt_of_nonneg (fun k ↦ (hc k).1.le) hsc).tsum_lt_tsum (fun k ↦
    (mul_le_mul_of_nonneg_right (by simpa using le_abs_self ((-1 : ℝ) ^ k))
      (hc k).1.le).trans_eq (one_mul _))
    (show (-1 : ℝ) ^ 1 * c 1 < c 1 by norm_num; linarith [(hc 1).1]) hsc
  have hc_cast k : (1 / 4 : ℂ) ^ ((3 : ℂ) / 2 * (k.choose 2 : ℂ)) * (TauCeti.qPochhammer (1 / 2 : ℂ)
      (1 / 4) k / (TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 4) k * TauCeti.qPochhammer (1 / 4)
      (1 / 4) k)) * (1 / 2 : ℂ) ^ k * QCalculus.extonQExp (1 / 4) ((1 / 2 : ℂ) *
      ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ k) = ((c k : ℝ) : ℂ) := by
    rw [QCalculus.extonQExp_def, cpow_half_one_quarter]
    have hpow : (1 / 4 : ℂ) ^ ((3 : ℂ) / 2 * (k.choose 2 : ℂ)) =
        (((1 / 4 : ℝ) ^ ((3 : ℝ) / 2 * (k.choose 2 : ℝ)) : ℝ) : ℂ) := by
      symm; rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
    have he := deformedQExp_ofReal (1 / 4) (1 / 2) ((1 / 2 : ℝ) * (1 / 2) ^ k)
    dsimp [c]; simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      ← qPochhammer_ofReal]; push_cast at he ⊢
    rw [div_mul_cancel_left₀ (qPochhammer_half_quarter_ne k), hpow, he, one_div]
  rw [hrep, div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)),
    one_mul, one_mul, tsum_eq_ofReal_tsum (g := fun k ↦ (-1 : ℝ) ^ k * c k) fun k ↦ by
      have := hc_cast k; push_cast; rw [← this]; ring, tsum_eq_ofReal_tsum hc_cast]
  exact Complex.ofReal_injective.ne (ne_of_lt hreal_lt)

end MehlerFormula

section SrivastavaAgarwal

/-- Srivastava--Agarwal generating function for deformed homogeneous polynomials
(`cimart.tex:1515-1529`, `coro8`). -/
theorem srivastavaAgarwal_deformedHomogPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {a q t u x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hu : ‖u‖ ≤ 1)
    (huty : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖t * y‖ < 1))
    (hatx : ∀ k : ℕ, a * t * x * q ^ k ≠ 1) :
    (∑' n : ℕ, deformedHomogPoly x y u q n *
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) * t ^ n) =
      (TauCeti.qPochhammerInf (a * t * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, (u * q) ^ (k.choose 2) *
          ((-a * t * y) ^ k * TauCeti.qPochhammer (t * x) q k /
            (TauCeti.qPochhammer (a * t * x) q k * TauCeti.qPochhammer q q k)) *
          QCalculus.deformedQExp q u (t * y * u ^ k) := by
  have huq : ‖u * q‖ < 1 :=
    (norm_mul u q).trans_lt ((mul_le_of_le_one_left (norm_nonneg q) hu).trans_lt hq)
  have hm := mehler_deformedHomogPoly (q := q) (t := t) (u := u) (v := q) (x := x) (y := y)
    (z := 1) (w := -a) hq (by simpa only [mul_one] using htx) hu (Or.inl hq) (Or.inl huq)
    (by simpa only [mul_one] using huty)
  rw [show (∑' n : ℕ, deformedHomogPoly x y u q n * (TauCeti.qPochhammer a q n /
      TauCeti.qPochhammer q q n) * t ^ n) = ∑' n : ℕ, deformedHomogPoly x y u q n *
      deformedHomogPoly 1 (-a) q q n * (t ^ n / TauCeti.qPochhammer q q n) from
      tsum_congr fun n ↦ by rw [← cauchyPoly_eq_deformedHomogPoly, cauchyPoly_one_left]; ring,
    hm, ← tsum_mul_left, ← tsum_mul_left]
  simp only [mul_one]; refine tsum_congr fun k ↦ ?_
  rw [show t * -a * x * q ^ k = -(a * t * x * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    qPochhammerInf_split_div hq hatx k, show t * -a * y = -a * t * y by ring]; ring

/-- Srivastava--Agarwal generating function for generalized Rogers--Szegő polynomials
(`cimart.tex:1531-1541`). -/
theorem srivastavaAgarwal_rogersSzego {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a q t x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1) (hty : ‖t * y‖ < 1)
    (hatx : ∀ k : ℕ, a * t * x * q ^ k ≠ 1) :
    (∑' n : ℕ, QCalculus.rogersSzego n q x y *
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) * t ^ n) =
      (TauCeti.qPochhammerInf (a * t * x) q /
          (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (t * y) q)) *
        QCalculus.phi11 (t * x) (a * t * x) q (a * t * y) := by
  have h := srivastavaAgarwal_deformedHomogPoly (a := a) (q := q) (t := t) (u := 1)
    (x := x) (y := y) hq htx norm_one.le (Or.inr ⟨norm_one.le, hty⟩) hatx
  simp only [deformedHomogPoly_one_mid, one_mul, one_pow, mul_one,
    QCalculus.deformedQExp_one_mid hq hty] at h
  rw [h, ← tsum_qPochhammer_phi11 (t * x) (a * t * x) q (a * t * y), ← tsum_mul_left,
    ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [show -a * t * y = -(a * t * y) by ring]; ring

/-- Srivastava--Agarwal generating function for homogeneous Stieltjes--Wigert polynomials
(`cimart.tex:1542-1546`). -/
theorem srivastavaAgarwal_homogStieltjesWigert {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {a q t x y : 𝕜} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1)
    (hatx : ∀ k : ℕ, a * t * x * q ^ k ≠ 1) :
    (∑' n : ℕ, homogStieltjesWigert x y q n *
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) * t ^ n) =
      (TauCeti.qPochhammerInf (a * t * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, q ^ ((3 * k ^ 2 - k) / 2) *
          (TauCeti.qPochhammer (t * x) q k * (-a * t * y) ^ k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * t * x) q k)) *
          QCalculus.rogersRamanujanQExp q (t * y * q ^ (2 * k)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h := srivastavaAgarwal_deformedHomogPoly (a := a) (q := q) (t := t) (u := q ^ 2)
    (x := x) (y := q * y) hq htx hq2.le (Or.inl hq2) hatx
  simp only [← homogStieltjesWigert_eq_deformedHomogPoly] at h; rw [h]; congr 1
  refine tsum_congr fun k ↦ ?_
  have hexp : (q ^ 2 * q) ^ k.choose 2 * q ^ k = q ^ ((3 * k ^ 2 - k) / 2) := by
    rw [show q ^ 2 * q = q ^ 3 by ring, ← pow_mul, ← pow_add, three_mul_choose_two_add]
  rw [show t * (q * y) * (q ^ 2) ^ k = q * (t * y * q ^ (2 * k)) by rw [← pow_mul]; ring,
    ← QCalculus.rogersRamanujanQExp_def, show -a * t * (q * y) = q * (-a * t * y) by ring,
    mul_pow, ← hexp]; ring

/-- Repaired Srivastava--Agarwal generating function for Exton polynomials
(`cimart.tex:1548-1558`) with $(a t x; q)_\infty$, $(a t x; q)_k$, $(-a t y)^k$, and
$-t y q^{k/2}$. -/
theorem srivastavaAgarwal_extonPoly {a q t x y : ℂ} (hq : ‖q‖ < 1) (htx : ‖t * x‖ < 1)
    (hatx : ∀ k : ℕ, a * t * x * q ^ k ≠ 1) :
    (∑' n : ℕ, extonPoly x y q n *
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) * t ^ n) =
      (TauCeti.qPochhammerInf (a * t * x) q / TauCeti.qPochhammerInf (t * x) q) *
        ∑' k : ℕ, (q * q ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          (TauCeti.qPochhammer (t * x) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * t * x) q k)) *
          (-a * t * y) ^ k *
          QCalculus.phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ))
            (-(t * y * (q ^ (1 / 2 : ℂ)) ^ k)) := by
  have hsqq : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq
  have h := srivastavaAgarwal_deformedHomogPoly (a := a) (q := q) (t := t) (u := q ^ (1 / 2 : ℂ))
    (x := x) (y := y) hq htx hsqq.le (Or.inl hsqq) hatx
  simp only [← extonPoly_eq_deformedHomogPoly] at h; rw [h]; congr 1
  exact tsum_congr fun k ↦ by
    rw [← QCalculus.extonQExp_def, extonQExp_eq_phi11_cimart, mul_comm (q ^ (1 / 2 : ℂ)) q]; ring

/-- Disproof of `cimart.tex:1550-1558` at $a = 1 / 2$, $q = 1 / 4$, $t = 1 / 2$, $x = y = 1$. -/
theorem srivastavaAgarwal_extonPoly_cimart_false :
    (∑' n : ℕ, extonPoly (1 : ℂ) 1 (1 / 4) n *
        (TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 4) n / TauCeti.qPochhammer (1 / 4) (1 / 4) n) *
        (1 / 2 : ℂ) ^ n) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 4) /
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 4)) *
        ∑' k : ℕ, ((1 / 4 : ℂ) * (1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ (k.choose 2) *
          (TauCeti.qPochhammer ((1 / 2 : ℂ) * 1) (1 / 4) k /
            (TauCeti.qPochhammer (1 / 4) (1 / 4) k *
              TauCeti.qPochhammer ((1 / 2 : ℂ) * 1) (1 / 4) k)) *
          ((1 / 2 : ℂ) * (1 / 2 : ℂ) * 1) ^ k *
          QCalculus.phi11 0 (-((1 / 4 : ℂ) ^ (1 / 2 : ℂ))) ((1 / 4 : ℂ) ^ (1 / 2 : ℂ))
            ((1 / 2 : ℂ) * (1 / 2 : ℂ) * 1 * ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) ^ k) := by
  simp only [mul_one]
  let lhsTerm n : ℝ := deformedHomogPoly (1 : ℝ) 1 (1 / 2) (1 / 4) n *
    (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4) n / TauCeti.qPochhammer (1 / 4) (1 / 4) n) *
    (1 / 2 : ℝ) ^ n
  have hs_lhs : Summable lhsTerm := (summable_diag_of_summable_prod (summable_mehlerDiagTerm
    (q := (1 / 4 : ℝ)) (t := 1 / 2) (u := 1 / 2) (v := 1 / 4) (x := 1) (y := 1) (z := 1)
    (w := -(1 / 2)) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (Or.inl (by norm_num)) (Or.inl (by norm_num)))).congr fun n ↦ by
    dsimp [lhsTerm]; rw [← cauchyPoly_one_left (1 / 2 : ℝ) (1 / 4) n,
      cauchyPoly_eq_deformedHomogPoly, deformedHomogPoly_def, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [mehlerDiagTerm, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  have hlhs_ge : (5 / 3 : ℝ) ≤ ∑' n : ℕ, lhsTerm n := (show (5 / 3 : ℝ) ≤
      ∑ n ∈ Finset.range 2, lhsTerm n by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; dsimp [lhsTerm]
    norm_num [deformedHomogPoly_zero, deformedHomogPoly_one, TauCeti.qPochhammer_zero,
      TauCeti.qPochhammer_one]).trans (hs_lhs.sum_le_tsum (Finset.range 2) fun n _ ↦ by
    have := (qPochhammer_quarter_pos (a := 1 / 2) (by norm_num) n).le
    have := (qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) n).le
    have : 0 ≤ deformedHomogPoly (1 : ℝ) 1 (1 / 2) (1 / 4) n := by
      rw [deformedHomogPoly_def]; refine Finset.sum_nonneg fun k hk ↦ ?_
      rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one (by norm_num)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have := (qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) k).le
      have := (qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) (n - k)).le; positivity
    dsimp [lhsTerm]; positivity)
  let φ_rhs k : ℝ := QCalculus.phi11 0 (-(1 / 2 : ℝ)) (1 / 2) ((1 / 4 : ℝ) * (1 / 2) ^ k)
  let b k m : ℝ := (1 / 2 : ℝ) ^ m.choose 2 *
    ((1 / 4 : ℝ) * (1 / 2) ^ k) ^ m / TauCeti.qPochhammer (1 / 4) (1 / 4) m
  have hb0 k m : 0 ≤ b k m := by
    have := (qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) m).le; dsimp [b]; positivity
  have hb_geom k (m : ℕ) : b k m ≤ (1 / 3 : ℝ) ^ m := by
    induction m with
    | zero => simp [b]
    | succ m ih =>
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      have h2 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      have hstep : b k (m + 1) = b k m * ((1 / 2 : ℝ) ^ m * (1 / 4 * (1 / 2) ^ k) /
          (1 - (1 / 4 : ℝ) * (1 / 4) ^ m)) := by
        dsimp [b]; rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, pow_add, pow_succ,
          TauCeti.qPochhammer_succ, div_eq_mul_inv, mul_inv]; ring
      rw [hstep, pow_succ]
      exact mul_le_mul ih ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
        (div_nonneg (by positivity) (by linarith)) (by positivity)
  have hgeom3 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have hφ_eq k : φ_rhs k = ∑' m : ℕ, (-1 : ℝ) ^ m * b k m := by
    dsimp [φ_rhs]; rw [QCalculus.phi11_eq_tsum]; refine tsum_congr fun m ↦ ?_
    rw [TauCeti.qPochhammer_zero_left, ← QCalculus.qPochhammer_sq_sq (1 / 2 : ℝ) (1 / 2) m]
    norm_num; dsimp [b]; ring
  have hsf k : Summable fun m : ℕ ↦ (-1 : ℝ) ^ m * b k m :=
    summable_alt_of_nonneg (hb0 k) (Summable.of_nonneg_of_le (hb0 k) (hb_geom k) hgeom3)
  have hsum3 : ∑' m : ℕ, (1 / 3 : ℝ) ^ m = 3 / 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hφ_abs k : |φ_rhs k| ≤ 3 / 2 := (Real.norm_eq_abs _ ▸ hφ_eq k ▸ norm_tsum_le_tsum_norm
    (hsf k).norm).trans ((Summable.tsum_le_tsum (fun m ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (hb0 k m)]; exact hb_geom k m) (hsf k).norm hgeom3).trans_eq hsum3)
  have hφ0 : φ_rhs 0 ≤ 5 / 6 := by
    rw [hφ_eq 0, (hsf 0).tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr (hsf 0)).tsum_eq_zero_add]
    have htail : ∑' m : ℕ, (-1 : ℝ) ^ (m + 1 + 1) * b 0 (m + 1 + 1) ≤ 1 / 6 :=
      (((summable_nat_add_iff 2).mpr (hsf 0)).tsum_le_tsum (fun m ↦
        (mul_le_mul (by simpa using le_abs_self ((-1 : ℝ) ^ (m + 1 + 1))) (hb_geom 0 _)
          (hb0 0 _) zero_le_one).trans_eq (by rw [one_mul, pow_add]; ring))
        (hgeom3.mul_left (1 / 9 : ℝ))).trans_eq (by rw [tsum_mul_left, hsum3]; norm_num)
    have hb01 : b 0 0 = 1 ∧ b 0 1 = 1 / 3 := by simp [b, TauCeti.qPochhammer_one]; norm_num
    linarith [hb01.1, hb01.2]
  let pre k : ℝ :=
    (1 / 8 : ℝ) ^ k.choose 2 * (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k)⁻¹ * (1 / 4 : ℝ) ^ k
  let rhsTerm k : ℝ := pre k * φ_rhs k
  have hgeom4 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hrhs_bound k : |rhsTerm k| ≤ 9 / 4 * (1 / 4 : ℝ) ^ k := by
    have := (qPochhammer_quarter_pos (a := 1 / 4) (by norm_num) k).le
    have : (1 / 8 : ℝ) ^ k.choose 2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := qPochhammer_quarter_inv_le k
    have hpre : pre k ≤ 3 / 2 * (1 / 4 : ℝ) ^ k :=
      (show pre k ≤ 1 * (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ k by dsimp [pre]; gcongr).trans_eq (by ring)
    dsimp [rhsTerm]; rw [abs_mul, abs_of_nonneg (by dsimp [pre]; positivity)]
    exact (mul_le_mul hpre (hφ_abs k) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hs_rhs : Summable rhsTerm := Summable.of_norm_bounded (hgeom4.mul_left (9 / 4 : ℝ))
    fun k ↦ (Real.norm_eq_abs _).trans_le (hrhs_bound k)
  have hrhs_le : ∑' k : ℕ, rhsTerm k ≤ 19 / 12 := by
    rw [hs_rhs.tsum_eq_zero_add]
    have htail : ∑' k : ℕ, rhsTerm (k + 1) ≤ 3 / 4 := (((summable_nat_add_iff 1).mpr
      hs_rhs).tsum_le_tsum (fun k ↦ (le_abs_self _).trans ((hrhs_bound (k + 1)).trans_eq
        (by rw [pow_succ']; ring))) (hgeom4.mul_left (9 / 16 : ℝ))).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    linarith [show rhsTerm 0 ≤ 5 / 6 by simpa [rhsTerm, pre] using hφ0]
  rw [tsum_eq_ofReal_tsum (g := lhsTerm) fun n ↦ by
      have hp : deformedHomogPoly (1 : ℂ) 1 (1 / 2) (1 / 4) n =
          ((deformedHomogPoly (1 : ℝ) 1 (1 / 2) (1 / 4) n : ℝ) : ℂ) := by
        simpa using (map_deformedHomogPoly Complex.ofRealHom 1 1 (1 / 2 : ℝ) (1 / 4) n).symm
      dsimp [lhsTerm]; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        ← qPochhammer_ofReal, extonPoly_eq_deformedHomogPoly, cpow_half_one_quarter]
      push_cast; rw [hp],
    div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)), one_mul,
    tsum_eq_ofReal_tsum (g := rhsTerm) fun k ↦ by
      have hphi := phi11_ofReal 0 (-(1 / 2 : ℝ)) (1 / 2) ((1 / 4 : ℝ) * (1 / 2) ^ k)
      dsimp [rhsTerm, pre, φ_rhs]; simp only [cpow_half_one_quarter, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv, ← qPochhammer_ofReal]
      push_cast at hphi ⊢
      rw [mul_comm (TauCeti.qPochhammer (1 / 4) (1 / 4) k),
        div_mul_cancel_left₀ (qPochhammer_half_quarter_ne k),
        show (1 / 2 : ℂ) * (1 / 2) * (1 / 2) ^ k = (1 / 4 : ℂ) * (1 / 2) ^ k by ring, hphi,
        show (1 / 4 : ℂ) * (1 / 2 : ℂ) = 1 / 8 by norm_num,
        show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num, one_div]]
  exact Complex.ofReal_injective.ne (by linarith)

end SrivastavaAgarwal

end Papers.arxiv_2409_06878
