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

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 1: $q$-Shifted Factorials, $q$-Binomial Identities, and Generating Functions

Formalization of Section 1 (`cimart.tex:46-199`) of Ronald Orozco
López, *Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7):

1. $q$-shifted factorial identities (`eqn_iden1`--`eqn_iden4`), triangular-number identities,
   Gaussian $q$-binomial Pascal recurrences (`eqn_pascal`), and the $q^{-n}$-reversal formula.
2. Disproof (`qBinomial_cimart_neg_false`) and repair (`qBinomial_repaired`) of the sign error in
   the $q$-binomial theorem (`eqn_qbin_the`).
3. Classical $q$-exponential reductions $\mathrm{e}_q(z, 1)$, $\mathrm{e}_q(z, q)$,
   $\mathcal{E}_q(z)$, and $\mathcal{R}_q(z)$, and the generating function
   $\mathrm{e}_q(x t) \mathrm{e}_q(y t, u) = \sum_{n=0}^\infty \mathrm{R}_n(x, y; u \mid q)
   \frac{t^n}{(q; q)_n}$.

## Main declarations

* `qPochhammer_eq_qPochhammerInf_div`, `qPochhammer_eq_qPochhammerInf_div_of_forall`,
  `qPochhammer_add_eq`, `qPochhammer_two_mul_eq`, `qPochhammer_sq_sq_eq`.
* `choose_two_add`, `choose_two_sub`, `qBinom_pascal_left`, `qBinom_pascal_right`,
  `qBinom_eq_qPochhammer_inv_pow`, `qBinom_eq_qPochhammer_inv_pow_of_norm_lt_one`.
* `qBinomial_cimart_neg_false`, `qBinomial_repaired`.
* `deformedQExp_one_mid_eq_phi10`, `deformedQExp_self_mid_eq_phi00`,
  `deformedQExp_neg_self_mid_eq_phi00`, `extonQExp_eq_phi11_cimart`,
  `rogersRamanujanQExp_eq_tsum_cimart`, `hasSum_rogersSzego_gf`, `rogersSzego_gf`.

## Source correspondence

* `cimart.tex:67-70` (`eqn_iden1`--`eqn_iden4`): `qPochhammer_eq_qPochhammerInf_div`,
  `qPochhammer_add_eq`, `qPochhammer_two_mul_eq`, `qPochhammer_sq_sq_eq`.
* `cimart.tex:74-86` (`eqn_pascal`): `choose_two_add`, `choose_two_sub`, `qBinom_pascal_left`,
  `qBinom_pascal_right`, `qBinom_eq_qPochhammer_inv_pow`.
* `cimart.tex:98-144` (`eqn_qbin_the`): `qBinomial_cimart_neg_false`, `qBinomial_repaired`,
  `deformedQExp_one_mid_eq_phi10`, `deformedQExp_self_mid_eq_phi00`,
  `deformedQExp_neg_self_mid_eq_phi00`, `extonQExp_eq_phi11_cimart`,
  `rogersRamanujanQExp_eq_tsum_cimart`, `hasSum_rogersSzego_gf`, `rogersSzego_gf`.

## Formalization Notes

* `cimart.tex:98-103` (`eqn_qbin_the`): the paper writes $-z$ on the left-hand side of
  ${}_1\phi_0(a; -; q, -z)$ while writing $+z$ in the infinite product and series; refuted in
  `qBinomial_cimart_neg_false` and repaired in `qBinomial_repaired`.
-/

public section

namespace Papers.arxiv_2409_06878

section Section1

/-- Ratio representation of the finite $q$-shifted factorial:
$(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ for $\lVert q \rVert < 1$ and
$(a q^n; q)_\infty \ne 0$. -/
theorem qPochhammer_eq_qPochhammerInf_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ)
    (hn : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q :=
  eq_div_of_mul_eq hn (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n).symm

/-- Ratio representation $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ under nonvanishing
$a q^{n + k} \ne 1$ for all $k \in \mathbb{N}$. -/
theorem qPochhammer_eq_qPochhammerInf_div_of_forall {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) (ha : ∀ k : ℕ, a * q ^ n * q ^ k ≠ 1) :
    TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q :=
  qPochhammer_eq_qPochhammerInf_div a hq n (TauCeti.qPochhammerInf_ne_zero hq ha)

/-- Additive index shift $(a; q)_{n + k} = (a; q)_n (a q^n; q)_k$ in any commutative ring. -/
theorem qPochhammer_add_eq {R : Type*} [CommRing R] (a q : R) (n k : ℕ) :
    TauCeti.qPochhammer a q (n + k) =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (a * q ^ n) q k :=
  TauCeti.qPochhammer_add a q n k

/-- Even-index base-squaring identity $(a; q)_{2 n} = (a; q^2)_n (a q; q^2)_n$. -/
theorem qPochhammer_two_mul_eq {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer a q (2 * n) =
      TauCeti.qPochhammer a (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n :=
  QCalculus.qPochhammer_two_mul a q n

/-- Square-argument factorization $(a^2; q^2)_n = (a; q)_n (-a; q)_n$. -/
theorem qPochhammer_sq_sq_eq {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer (a ^ 2) (q ^ 2) n =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (-a) q n :=
  QCalculus.qPochhammer_sq_sq a q n

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  cases m with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Triangular-number addition identity $\binom{n + k}{2} = \binom{n}{2} + \binom{k}{2} + n k$.
-/
theorem choose_two_add (n k : ℕ) :
    (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  have h1 := two_mul_choose_two_add (n + k)
  have h2 := two_mul_choose_two_add n
  have h3 := two_mul_choose_two_add k
  nlinarith

/-- Triangular-number subtraction identity over $\mathbb{Z}$ for $k \le n$:
$\binom{n - k}{2} = \binom{n}{2} + \binom{k}{2} + k (1 - n)$. -/
theorem choose_two_sub {n k : ℕ} (hkn : k ≤ n) :
    (((n - k).choose 2 : ℕ) : ℤ) =
      (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  have h1 := two_mul_choose_two_add (n - k)
  have h2 := two_mul_choose_two_add n
  have h3 := two_mul_choose_two_add k
  zify [hkn] at h1 h2 h3 ⊢
  nlinarith

/-- First $q$-Pascal identity:
$\binom{n + 1}{k + 1}_q = \binom{n}{k + 1}_q + q^{n - k} \binom{n}{k}_q$. -/
theorem qBinom_pascal_left {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q (n + 1) (k + 1) =
      QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k :=
  QAnalogue.qBinom_succ_succ' q n k

/-- Second $q$-Pascal identity:
$\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q + \binom{n}{k}_q$. -/
theorem qBinom_pascal_right {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q (n + 1) (k + 1) =
      q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) + QAnalogue.qBinom q n k :=
  QAnalogue.qBinom_succ_succ q n k

/-- Reversal formula for Gaussian $q$-binomial coefficients over any field:
$\binom{n}{k}_q = \frac{(q^{-n}; q)_k}{(q; q)_k} (-q^n)^k q^{-\binom{k}{2}}$. -/
theorem qBinom_eq_qPochhammer_inv_pow {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) (hqk : TauCeti.qPochhammer q q k ≠ 0)
    (hqnk : TauCeti.qPochhammer q q (n - k) ≠ 0) :
    QAnalogue.qBinom q n k =
      TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k *
        (-q ^ n) ^ k * (q ^ (k.choose 2))⁻¹ := by
  rw [QCalculus.qPochhammer_inv_pow_eq hq hkn hqnk,
    QCalculus.qBinom_eq_qPochhammer_div hkn hqk hqnk,
    neg_eq_neg_one_mul (q ^ n), mul_pow, ← pow_mul]
  have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hqch : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq
  have hqnk_pow : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  field_simp [hqk, hqnk, hqch, hqnk_pow]
  calc
    TauCeti.qPochhammer q q n
        = TauCeti.qPochhammer q q n * 1 := (mul_one _).symm
    _ = TauCeti.qPochhammer q q n * ((-1 : K) ^ k * (-1 : K) ^ k) := by rw [hsq]
    _ = _ := by ring

/-- Reversal formula for Gaussian $q$-binomial coefficients in a normed field with
$0 < \lVert q \rVert < 1$. -/
theorem qBinom_eq_qPochhammer_inv_pow_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q n k =
      TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k *
        (-q ^ n) ^ k * (q ^ (k.choose 2))⁻¹ :=
  qBinom_eq_qPochhammer_inv_pow hq0 hkn (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 k)
    (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (n - k))

private lemma qPochhammerInf_pos_half (c : ℝ) (hc : ‖c‖ < 1) :
    0 < TauCeti.qPochhammerInf c (1 / 2) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc
  have hge : 0 ≤ TauCeti.qPochhammerInf c (1 / 2) :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq c) <|
      Filter.Eventually.of_forall fun m ↦ Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr <| by
        have hk : ‖c * (1 / 2 : ℝ) ^ k‖ ≤ ‖c‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (by positivity) hq.le)
        exact (le_abs_self _).trans (hk.trans hc.le)
  exact lt_of_le_of_ne hge hne.symm

private lemma qPochhammer_neg_quarter_ge_one (m : ℕ) :
    (1 : ℝ) ≤ TauCeti.qPochhammer (-(1 / 4 : ℝ)) (1 / 2) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2) ^ m := by positivity
    nlinarith

private lemma qPochhammer_quarter_le_one (m : ℕ) :
    TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) m ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have h0 : 0 ≤ TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 2) m :=
      (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) m).le
    exact (mul_le_of_le_one_right h0 (sub_le_self _ (by positivity))).trans ih

/-- Disproof of the literal sign in `cimart.tex:98-103` (`eqn_qbin_the`): at $a = 0$, $q = 1 / 2$,
$z = 1 / 2$, ${}_1\phi_0(0; -; 1/2, -1/2) \ne \frac{(0; 1/2)_\infty}{(1/2; 1/2)_\infty}$. -/
theorem qBinomial_cimart_neg_false :
    QCalculus.basicHypergeom ![(0 : ℝ)] ![] (1 / 2) (-(1 / 2)) ≠
      TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) (1 / 2) /
        TauCeti.qPochhammerInf (1 / 2) (1 / 2) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [QCalculus.basicHypergeom_one_zero (0 : ℝ) hq (by norm_num)]
  simp only [zero_mul, TauCeti.qPochhammerInf_zero_left]
  have h_neg_ge : (3 / 2 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (-(1 / 2 : ℝ))) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m, TauCeti.qPochhammer_succ_left,
      show -(1 / 2 : ℝ) * (1 / 2) = -(1 / 4) by norm_num]
    have hp := qPochhammer_neg_quarter_ge_one m
    nlinarith
  have h_pos_le : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≤ 1 / 2 := by
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hq (1 / 2 : ℝ)) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m, TauCeti.qPochhammer_succ_left, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    have hp := qPochhammer_quarter_le_one m
    nlinarith
  have h_pos_gt := qPochhammerInf_pos_half (1 / 2) (by norm_num)
  have h_lhs_le : (1 : ℝ) / TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) ≤ 2 / 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h_rhs_ge : (2 : ℝ) ≤ (1 : ℝ) / TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
    (le_div_iff₀ h_pos_gt).mpr (by linarith)
  linarith

/-- Repaired $q$-binomial theorem (`cimart.tex:98-103`): for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$, ${}_1\phi_0(a; -; q, z) = \frac{(a z; q)_\infty}{(z; q)_\infty} =
\sum_{n=0}^\infty \frac{(a; q)_n}{(q; q)_n} z^n$. -/
theorem qBinomial_repaired {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    QCalculus.basicHypergeom ![a] ![] q z =
        TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q ∧
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q =
        ∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n :=
  ⟨QCalculus.basicHypergeom_one_zero a hq hz, (QCalculus.tsum_qBinomial a hq hz).symm⟩

/-- Specialization of the deformed $q$-exponential at $u = 1$:
$\mathrm{e}_q(z, 1) = {}_1\phi_0(0; -; q, z) = (z; q)_\infty^{-1}$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$. -/
theorem deformedQExp_one_mid_eq_phi10 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    QCalculus.deformedQExp q 1 z = QCalculus.basicHypergeom ![0] ![] q z ∧
      QCalculus.basicHypergeom ![0] ![] q z = (TauCeti.qPochhammerInf z q)⁻¹ := by
  have h1 := QCalculus.basicHypergeom_one_zero (0 : 𝕜) hq hz
  rw [zero_mul, TauCeti.qPochhammerInf_zero_left, one_div] at h1
  exact ⟨(QCalculus.deformedQExp_one_mid hq hz).trans h1.symm, h1⟩

/-- Classical companion $q$-exponential $\mathrm{E}_q(z) = \mathrm{e}_q(z, q) =
{}_0\phi_0(-; -; q, -z) = (-z; q)_\infty$ for $\lVert q \rVert < 1$ (`cimart.tex:113-116`). -/
theorem deformedQExp_self_mid_eq_phi00 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (z : 𝕜) :
    QCalculus.deformedQExp q q z = QCalculus.basicHypergeom ![] ![] q (-z) ∧
      QCalculus.basicHypergeom ![] ![] q (-z) = TauCeti.qPochhammerInf (-z) q := by
  have hphi : QCalculus.basicHypergeom ![] ![] q (-z) = TauCeti.qPochhammerInf (-z) q := by
    rw [QCalculus.basicHypergeom_def, ← QCalculus.tsum_euler_qPochhammerInf hq (-z)]
    refine tsum_congr fun k ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, mul_one,
      show ((1 : ℤ) + (0 : ℕ) - (0 : ℕ)) = 1 from rfl, zpow_one]
    ring
  have hde : QCalculus.deformedQExp q q z = TauCeti.qPochhammerInf (-z) q := by
    simpa only [neg_neg] using QCalculus.deformedQExp_self_mid hq (-z)
  exact ⟨hde.trans hphi.symm, hphi⟩

/-- Specialization of the deformed $q$-exponential at $u = q$ and $-z$:
$\mathrm{e}_q(-z, q) = {}_0\phi_0(-; -; q, z) = (z; q)_\infty$ for $\lVert q \rVert < 1$
(`cimart.tex:129`). -/
theorem deformedQExp_neg_self_mid_eq_phi00 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (z : 𝕜) :
    QCalculus.deformedQExp q q (-z) = QCalculus.basicHypergeom ![] ![] q z ∧
      QCalculus.basicHypergeom ![] ![] q z = TauCeti.qPochhammerInf z q := by
  simpa only [neg_neg] using deformedQExp_self_mid_eq_phi00 hq (-z)

/-- Exton $q$-exponential reduction (`cimart.tex:130-133`):
$\mathrm{e}_q(z, \sqrt{q}) = {}_1\phi_1(0; -\sqrt{q}; \sqrt{q}, -z)$. -/
theorem extonQExp_eq_phi11_cimart (q z : ℂ) :
    QCalculus.extonQExp q z = QCalculus.phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) (-z) :=
  QCalculus.extonQExp_eq_phi11 q z

/-- Rogers--Ramanujan $q$-exponential series (`cimart.tex:134`):
$\mathrm{e}_q(q z, q^2) = \sum_{n=0}^\infty q^{n^2} \frac{z^n}{(q; q)_n}$. -/
theorem rogersRamanujanQExp_eq_tsum_cimart {𝕜 : Type*} [NormedField 𝕜] (q z : 𝕜) :
    QCalculus.rogersRamanujanQExp q z =
      ∑' n : ℕ, q ^ (n ^ 2) * (z ^ n / TauCeti.qPochhammer q q n) :=
  QCalculus.rogersRamanujanQExp_eq_tsum q z

/-- Generating function (`HasSum` form) for $\mathrm{R}_n(x, y; u \mid q)$ (`cimart.tex:144`):
$\mathrm{e}_q(x t) \mathrm{e}_q(y t, u) =
\sum_{n=0}^\infty \mathrm{R}_n(x, y; u \mid q) \frac{t^n}{(q; q)_n}$. -/
theorem hasSum_rogersSzego_gf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y t : 𝕜)
    {q u : 𝕜} (hq : ‖q‖ < 1) (hxt : ‖x * t‖ < 1)
    (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * t‖ < 1)) :
    HasSum (fun n : ℕ ↦ deformedHomogPoly x y u q n * t ^ n / TauCeti.qPochhammer q q n)
      (QCalculus.deformedQExp q 1 (x * t) * QCalculus.deformedQExp q u (y * t)) := by
  have hsx := QCalculus.summable_norm_deformedQExpTerm hq (Or.inr ⟨norm_one.le, hxt⟩)
  have hsy := QCalculus.summable_norm_deformedQExpTerm hq huy
  have hc := hasSum_sum_range_mul_of_summable_norm hsy hsx
  rw [← QCalculus.deformedQExp_eq_tsum, ← QCalculus.deformedQExp_eq_tsum,
    mul_comm (QCalculus.deformedQExp q u (y * t))] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [deformedHomogPoly_def, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have hqnk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - k)
  have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have htn : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def, one_pow, one_mul,
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkn, mul_pow, mul_pow, htn]
  field_simp [hqk, hqnk, hqn]

/-- Generating function (`tsum` form) for $\mathrm{R}_n(x, y; u \mid q)$ (`cimart.tex:144`). -/
theorem rogersSzego_gf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y t : 𝕜) {q u : 𝕜}
    (hq : ‖q‖ < 1) (hxt : ‖x * t‖ < 1) (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * t‖ < 1)) :
    QCalculus.deformedQExp q 1 (x * t) * QCalculus.deformedQExp q u (y * t) =
      ∑' n : ℕ, deformedHomogPoly x y u q n * t ^ n / TauCeti.qPochhammer q q n :=
  (hasSum_rogersSzego_gf x y t hq hxt huy).tsum_eq.symm

end Section1

end Papers.arxiv_2409_06878
