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

import PaperLib.Analysis.QCalculus.RogersRamanujan
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 6.1: Deformed Generating Functions and the Generalized $q$-Binomial Theorem

Formalization of Section 6.1 (`cimart.tex:801-1036`) of Ronald
Orozco López (`arXiv:2409.06878`), covering:

1. `theo_v_gen_func` (`HasSum`, `Summable`, and `tsum` forms) for
   $\sum_{n=0}^\infty v^{\binom{n}{2}} \mathrm{R}_n(x, y; u \mid q) \frac{z^n}{(q; q)_n}$ via
   double-sum diagonalization on $\mathbb{N} \times \mathbb{N}$.
2. `coro5` ($u = v^{-1}$) and `eqn_qRq_inv` ($v = q$, $u = q^{-1}$).
3. Counterexamples and sharp repairs for the $v = q^2$ and $v = \sqrt{q}$ specializations of
   `coro5`.
4. `coro6` (generalized $q$-binomial theorem at $v = 1$) and its four specializations to
   $\mathrm{h}_n(x \mid q)$, $\mathrm{P}_n(x, y)$, $\mathrm{S}_n$ (disproof + repair via
   `QCalculus.rogersRamanujan_first` and `QCalculus.rogersRamanujan_second`), and
   $\mathrm{E}_n(x, y; q)$.
5. `coro7` (alternating $v = q$ generating function) and its four specializations to
   $\mathrm{r}_n$, $\mathrm{P}_n$ (disproof + sign repair), $\mathrm{S}_n$ (disproof + repair),
   and $\mathrm{E}_n$.

## Source correspondence

* `cimart.tex:803-816` (`theo_v_gen_func`): `hasSum_theo_v_gen_func`, `summable_theo_v_gen_func`,
  `theo_v_gen_func`.
* `cimart.tex:818-841` (`coro5`, `eqn_qRq-`): `coro5`, `eqn_qRq_inv`.
* `cimart.tex:843-873`: `theo_v_gen_func_sq_cimart_false`, `theo_v_gen_func_sq_of_sq`,
  `theo_v_gen_func_sq`.
* `cimart.tex:875-924`: `theo_v_gen_func_sqrt_cimart_false`, `theo_v_gen_func_sqrt_of_sq`,
  `theo_v_gen_func_sqrt`.
* `cimart.tex:928-966` (`coro6`): `coro6`, `coro6_rogersSzegoUnivar`, `coro6_cauchyPoly`,
  `coro6_stieltjesWigert_cimart_false`, `coro6_stieltjesWigert_rogersRamanujanQExp`,
  `coro6_stieltjesWigert_one`, `coro6_stieltjesWigert_q`, `coro6_extonPoly`.
* `cimart.tex:969-1036` (`coro7`): `coro7`, `coro7_rogersSzego`, `coro7_cauchyPoly_cimart_false`,
  `coro7_cauchyPoly`, `coro7_stieltjesWigert_cimart_false`, `coro7_stieltjesWigert`,
  `coro7_extonPoly_of_sq`, `coro7_extonPoly`.

## Formalization Notes

* `cimart.tex:845-854, 870`: writes $(y z; q)_\infty^{-1}$, $\sqrt{y z}$, $\sqrt{y z q}$ instead
  of $(q y z; q)_\infty^{-1}$, $\sqrt{q y z}$, $\sqrt{q^2 y z}$, and in line 852 writes $q^2 x z$
  instead of $q x z$ (`theo_v_gen_func_sq_cimart_false`, `theo_v_gen_func_sq`).
* `cimart.tex:879-892`: statement places $y z$ and $\sqrt{q} y z$ in the denominator of
  ${}_3\phi_4$ instead of the numerator of ${}_2\phi_3$ (`theo_v_gen_func_sqrt_cimart_false`,
  `theo_v_gen_func_sqrt`).
* `cimart.tex:950, 954` (`coro6`, $\mathrm{S}_n$ bullet): writes $(x y^{-1}; q)_\infty$ instead of
  $(x y; q)_\infty$ (`coro6_stieltjesWigert_cimart_false`, `coro6_stieltjesWigert_one`,
  `coro6_stieltjesWigert_q`).
* `cimart.tex:1007-1015` (`coro7`, $\mathrm{P}_n$ bullet): writes $-y z$ instead of $+y z$ in
  ${}_0\phi_1(-; x z; q, y z)$ (`coro7_cauchyPoly_cimart_false`, `coro7_cauchyPoly`).
* `cimart.tex:1017-1025` (`coro7`, $\mathrm{S}_n$ bullet): drops the factor $q$ in $q y z$ and
  writes malformed ${}_0\phi_2(0; x z, 0; q, y z)$ instead of ${}_0\phi_2(-; x z, 0; q, q y z) =
  {}_1\phi_3(0; x z, 0, 0; q, q y z)$ (`coro7_stieltjesWigert_cimart_false`,
  `coro7_stieltjesWigert`).
-/

public section

namespace Papers.arxiv_2409_06878

section PrivateHelpers

private lemma two_mul_choose_two_add' (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma choose_two_two_mul (k : ℕ) : (2 * k).choose 2 = 4 * k.choose 2 + k := by
  have h1 := two_mul_choose_two_add' (2 * k)
  have h2 := two_mul_choose_two_add' k
  have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  linarith

private lemma choose_two_two_mul_add_one (k : ℕ) :
    (2 * k + 1).choose 2 = 4 * k.choose 2 + 3 * k := by
  have h1 := two_mul_choose_two_add' (2 * k + 1)
  have h2 := two_mul_choose_two_add' k
  have hsq : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  linarith

private lemma qBinom_div_qPochhammer' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k m : ℕ} (hkm : k ≤ m) :
    QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m =
      (TauCeti.qPochhammer q q k)⁻¹ * (TauCeti.qPochhammer q q (m - k))⁻¹ := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkm, div_div,
    mul_comm (TauCeti.qPochhammer q q k * _), ← div_div,
    div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m), one_div, mul_inv]

private lemma norm_pow_mul_lt_one' {𝕜 : Type*} [NormedField 𝕜] {q c : 𝕜} (hq : ‖q‖ < 1)
    (hc : ‖c‖ < 1) (k : ℕ) : ‖c * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hc

private lemma inv_qPochhammerInf_split_div' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (k : ℕ) :
    (TauCeti.qPochhammerInf (c * q ^ k) q)⁻¹ =
      TauCeti.qPochhammer c q k / TauCeti.qPochhammerInf c q := by
  refine eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc) ?_
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k, mul_comm, mul_inv_cancel_right₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_mul_lt_one' hq hc k))]

private lemma qPochhammerInf_split_div' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ k) q =
      TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q k :=
  eq_div_of_mul_eq (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j)
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k])

private lemma cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma norm_sq_lt_one_imp_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q sqq : 𝕜}
    (hsq : sqq ^ 2 = q) (hq : ‖q‖ < 1) : ‖sqq‖ < 1 := by
  have h2 : ‖sqq‖ ^ 2 < 1 := by rw [← norm_pow, hsq]; exact hq
  by_contra h
  push Not at h
  have : (1 : ℝ) ≤ ‖sqq‖ ^ 2 := by nlinarith
  linarith

private lemma norm_cpow_half_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 :=
  norm_sq_lt_one_imp_norm_lt_one (cpow_half_sq' q) hq

private lemma neg_one_pow_sq_self {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_mul_pow_choose_two_sq {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    ((-1 : R) ^ k * q ^ (k.choose 2)) ^ 2 = q ^ (2 * k.choose 2) := by
  rw [mul_pow, ← pow_mul (-1 : R) k 2, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul,
    ← pow_mul, mul_comm _ 2]

private lemma neg_one_pow_three {R : Type*} [Ring R] (k : ℕ) :
    ((-1 : R) ^ k) ^ 3 = (-1 : R) ^ k := by
  rw [pow_succ, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma ofReal_qPochhammer (a q : ℝ) (n : ℕ) :
    ((TauCeti.qPochhammer a q n : ℝ) : ℂ) = TauCeti.qPochhammer (a : ℂ) (q : ℂ) n := by
  have h := TauCeti.map_qPochhammer Complex.ofRealHom a q n
  simp only [Complex.ofRealHom_eq_coe] at h
  exact h

private lemma ofReal_qPochhammerInf {a q : ℝ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq
  have ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n)
      Filter.atTop (nhds ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) := by
    rw [show (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n) =
        Complex.ofReal ∘ TauCeti.qPochhammer a q from
      funext fun n ↦ (ofReal_qPochhammer a q n).symm]
    exact (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  exact tendsto_nhds_unique ht (TauCeti.tendsto_qPochhammer hqc (a : ℂ))

private lemma ofReal_basicHypergeom {r s : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ) (q z : ℝ) :
    QCalculus.basicHypergeom (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (q : ℂ) (z : ℂ) =
      ((QCalculus.basicHypergeom a b q z : ℝ) : ℂ) := by
  rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  change _ = Complex.ofRealHom (QCalculus.basicHypergeomTerm a b q z k)
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
  simp only [map_mul, map_div₀, map_prod, map_pow, map_zpow₀, map_neg, map_one,
    TauCeti.map_qPochhammer, Complex.ofRealHom_eq_coe]

private lemma qPochhammerInf_real_pos {a q : ℝ} (ha : a < 1) (ha' : ‖a‖ < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ‖q‖ < 1) : 0 < TauCeti.qPochhammerInf a q :=
  lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a)
    (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq0 hq1 m).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha').symm

private lemma tsum_alternating_pair_le {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ m : ℕ, f (2 * m + 1) + f (2 * m + 2) ≤ 0) : ∑' k : ℕ, f k ≤ f 0 := by
  rw [hf.tsum_eq_zero_add]
  have hf1 : Summable fun k : ℕ ↦ f (k + 1) := (summable_nat_add_iff 1).mpr hf
  have he : Summable fun m : ℕ ↦ f (2 * m + 1) :=
    hf1.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun m : ℕ ↦ f (2 * m + 2) :=
    hf1.comp_injective (fun _ _ h ↦ by omega)
  have hsum : (∑' k : ℕ, f (k + 1)) = ∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)) := by
    rw [← tsum_even_add_odd (f := fun k ↦ f (k + 1)) he ho, he.tsum_add ho]
  rw [hsum]
  have hn : ∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)) ≤ 0 := tsum_nonpos hpair
  linarith

private lemma tsum_alternating_pair_two_le {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ m : ℕ, f (2 * m + 3) + f (2 * m + 4) ≤ 0) :
    ∑' k : ℕ, f k ≤ f 0 + f 1 + f 2 := by
  rw [hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add,
    ((summable_nat_add_iff 2).mpr hf).tsum_eq_zero_add]
  have hf3 : Summable fun k : ℕ ↦ f (k + 3) := (summable_nat_add_iff 3).mpr hf
  have he : Summable fun m : ℕ ↦ f (2 * m + 3) :=
    hf3.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun m : ℕ ↦ f (2 * m + 4) :=
    hf3.comp_injective (fun _ _ h ↦ by omega)
  have hsum : (∑' k : ℕ, f (k + 3)) = ∑' m : ℕ, (f (2 * m + 3) + f (2 * m + 4)) := by
    rw [← tsum_even_add_odd (f := fun k ↦ f (k + 3)) he ho, he.tsum_add ho]
  rw [hsum]
  have hn : ∑' m : ℕ, (f (2 * m + 3) + f (2 * m + 4)) ≤ 0 := tsum_nonpos hpair
  linarith

private lemma lt_tsum_alternating_pair_two {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ m : ℕ, 0 ≤ f (2 * m + 2) + f (2 * m + 3)) (h0 : 0 < f 2 + f 3) :
    f 0 + f 1 < ∑' k : ℕ, f k := by
  rw [hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add]
  have hf2 : Summable fun k : ℕ ↦ f (k + 2) := (summable_nat_add_iff 2).mpr hf
  have he : Summable fun m : ℕ ↦ f (2 * m + 2) :=
    hf2.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun m : ℕ ↦ f (2 * m + 3) :=
    hf2.comp_injective (fun _ _ h ↦ by omega)
  have hsum : (∑' k : ℕ, f (k + 2)) = ∑' m : ℕ, (f (2 * m + 2) + f (2 * m + 3)) := by
    rw [← tsum_even_add_odd (f := fun k ↦ f (k + 2)) he ho, he.tsum_add ho]
  have hpos : f 2 + f 3 ≤ ∑' m : ℕ, (f (2 * m + 2) + f (2 * m + 3)) := by
    have hs := (he.add ho).sum_le_tsum {0} (fun m _ ↦ hpair m)
    simpa only [Finset.sum_singleton, mul_zero, zero_add] using hs
  rw [hsum]
  linarith

private lemma half_choose_step {c : ℕ} {z : ℝ} (hz : 0 ≤ z) {n : ℕ}
    (hmain : (1 / 2 : ℝ) ^ (c * n) * z / (1 - (1 / 2 : ℝ) ^ (n + 1)) ≤ 1) :
    (1 / 2 : ℝ) ^ (c * (n + 1).choose 2) * z ^ (n + 1) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) (n + 1) ≤
      (1 / 2 : ℝ) ^ (c * n.choose 2) * z ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n := by
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  have hqp := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) n
  have hden : TauCeti.qPochhammer (1 / 2) (1 / 2) (n + 1) =
      TauCeti.qPochhammer (1 / 2) (1 / 2) n * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  rw [hch, mul_add c, pow_add, pow_succ z n, hden, div_eq_mul_inv, mul_inv]
  have hfac : (1 / 2 : ℝ) ^ (c * n.choose 2) * (1 / 2 : ℝ) ^ (c * n) * (z ^ n * z) *
        ((TauCeti.qPochhammer (1 / 2) (1 / 2) n)⁻¹ * (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹) =
      ((1 / 2 : ℝ) ^ (c * n.choose 2) * z ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n) *
        ((1 / 2 : ℝ) ^ (c * n) * z / (1 - (1 / 2 : ℝ) ^ (n + 1))) := by ring
  exact hfac ▸ mul_le_of_le_one_right (by positivity) hmain

private lemma qPochhammer_real_le_one {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (m : ℕ) : TauCeti.qPochhammer a q m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have h0 := (TauCeti.qPochhammer_pos ha1 hq0 hq1 m).le
    exact (mul_le_of_le_one_right h0 (sub_le_self _ (by positivity))).trans ih

private lemma qPochhammer_real_lt_one {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {m : ℕ} (hm : 1 ≤ m) : TauCeti.qPochhammer a q m < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k, TauCeti.qPochhammer_succ_left]
  have h0 := TauCeti.qPochhammer_pos (show a * q < 1 by nlinarith) hq0 hq1 k
  have hle := qPochhammer_real_le_one (mul_nonneg ha0.le hq0) (by nlinarith) hq0 hq1 k
  nlinarith

private lemma basicHypergeom_zero_right' {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q : 𝕜) :
    QCalculus.basicHypergeom a b q 0 = 1 := by
  rw [QCalculus.basicHypergeom_def, tsum_eq_single 0]
  · exact QCalculus.basicHypergeomTerm_zero a b q 0
  · intro k hk
    rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]

private lemma phi23_zero_lt_phi34 {a b1 b2 b3 q z : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb1_lt : b1 < 1) (hb2_lt : b2 < 1) (hb3_lt : b3 < 1)
    (hb1 : ‖b1‖ < 1) (hb2 : ‖b2‖ < 1) (hb3 : ‖b3‖ < 1)
    (hq0 : 0 < q) (hq1 : ‖q‖ < 1) (hz0 : 0 < z) :
    QCalculus.basicHypergeom ![a, 0] ![b1, b2, b3] q z <
      QCalculus.basicHypergeom ![0, 0, 0] ![b1, b2, b3, a] q z := by
  have hq_lt : q < 1 := (le_abs_self q).trans_lt hq1
  have hq_le : q ≤ 1 := hq_lt.le
  have hb : ∀ j : Fin 3, ∀ k : ℕ, ![b1, b2, b3] j * q ^ k ≠ 1 := fun j k h ↦ by
    have hj : ‖![b1, b2, b3] j‖ < 1 := by fin_cases j <;> assumption
    exact (norm_pow_mul_lt_one' hq1 hj k).ne (by rw [h, norm_one])
  have hb' : ∀ j : Fin 4, ∀ k : ℕ, ![b1, b2, b3, a] j * q ^ k ≠ 1 := fun j k h ↦ by
    have hj : ‖![b1, b2, b3, a] j‖ < 1 := by
      fin_cases j
      · exact hb1
      · exact hb2
      · exact hb3
      · dsimp; rwa [abs_of_nonneg ha0.le]
    exact (norm_pow_mul_lt_one' hq1 hj k).ne (by rw [h, norm_one])
  have hs1 := QCalculus.summable_basicHypergeomTerm_of_le (r := 2) (s := 3) (by omega)
    ![a, 0] hq1 hb z
  have hs2 := QCalculus.summable_basicHypergeomTerm_of_le (r := 3) (s := 4) (by omega)
    ![0, 0, 0] hq1 hb' z
  have hrel : ∀ m : ℕ, QCalculus.basicHypergeomTerm ![a, 0] ![b1, b2, b3] q z m =
      QCalculus.basicHypergeomTerm ![0, 0, 0] ![b1, b2, b3, a] q z m *
        TauCeti.qPochhammer a q m ^ 2 := fun m ↦ by
    rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_zero_left,
      mul_one, show ((1 : ℤ) + (3 : ℕ) - (2 : ℕ)) = ((2 : ℕ) : ℤ) from rfl,
      show ((1 : ℤ) + (4 : ℕ) - (3 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
    have ha_ne : TauCeti.qPochhammer a q m ≠ 0 :=
      (TauCeti.qPochhammer_pos ha1 hq0.le hq_le m).ne'
    field_simp [ha_ne]
  have hpos : ∀ m : ℕ, 0 < QCalculus.basicHypergeomTerm ![0, 0, 0] ![b1, b2, b3, a] q z m := by
    intro m
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_zero_left,
      mul_one, show ((1 : ℤ) + (4 : ℕ) - (3 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      neg_one_mul_pow_choose_two_sq]
    have hqq := TauCeti.qPochhammer_pos hq_lt hq0.le hq_le m
    have hb1p := TauCeti.qPochhammer_pos hb1_lt hq0.le hq_le m
    have hb2p := TauCeti.qPochhammer_pos hb2_lt hq0.le hq_le m
    have hb3p := TauCeti.qPochhammer_pos hb3_lt hq0.le hq_le m
    have hap := TauCeti.qPochhammer_pos ha1 hq0.le hq_le m
    positivity
  refine hs1.tsum_lt_tsum (fun m ↦ ?_) (i := 1) ?_ hs2
  · rw [hrel m]
    have hm_le := qPochhammer_real_le_one ha0.le ha1 hq0.le hq_le m
    have hm_nn := (TauCeti.qPochhammer_pos ha1 hq0.le hq_le m).le
    exact mul_le_of_le_one_right (hpos m).le (by nlinarith)
  · rw [hrel 1]
    have h1_lt := qPochhammer_real_lt_one ha0 ha1 hq0.le hq_le (le_refl 1)
    have h1_pos := TauCeti.qPochhammer_pos ha1 hq0.le hq_le 1
    exact mul_lt_of_lt_one_right (hpos 1) (by nlinarith)

end PrivateHelpers

section TheoVGenFuncAndCoro5

private noncomputable def theoVGenFuncTerm {𝕜 : Type*} [NormedField 𝕜]
    (x y z q u v : 𝕜) (k m : ℕ) : 𝕜 :=
  QCalculus.deformedQExpTerm q (u * v) (y * z) k *
    QCalculus.deformedQExpTerm q v (v ^ k * x * z) m

private lemma summable_theoVGenFuncTerm_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y z : 𝕜) {q u v : 𝕜} (hq : ‖q‖ < 1)
    (hvxz : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖x * z‖ < 1))
    (huvyz : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖y * z‖ < 1)) :
    Summable (Function.uncurry (theoVGenFuncTerm x y z q u v)) := by
  have hv1 : ‖v‖ ≤ 1 := hvxz.elim le_of_lt And.left
  have hprod := (QCalculus.summable_norm_deformedQExpTerm hq huvyz).mul_of_nonneg
    (QCalculus.summable_norm_deformedQExpTerm hq hvxz)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine Summable.of_norm_bounded hprod fun ⟨k, m⟩ ↦ ?_
  dsimp only [Function.uncurry, theoVGenFuncTerm]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def, norm_mul, norm_mul,
    norm_div, norm_div]
  gcongr
  rw [norm_pow, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  rw [mul_assoc, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv1)

private lemma sum_range_theoVGenFuncTerm_eq {𝕜 : Type*} [NormedField 𝕜] {x y z q u v : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), theoVGenFuncTerm x y z q u v k (n - k)) =
      v ^ (n.choose 2) * deformedHomogPoly x y u q n * (z ^ n / TauCeti.qPochhammer q q n) := by
  rw [deformedHomogPoly_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : k.choose 2 + (n - k).choose 2 + k * (n - k) = n.choose 2 := by
    have h := (choose_two_add k (n - k)).symm
    rwa [Nat.add_sub_cancel' hkn] at h
  have hzn : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  dsimp only [theoVGenFuncTerm]
  rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def,
    show v ^ (n.choose 2) * (QAnalogue.qBinom q n k * u ^ (k.choose 2) * x ^ (n - k) * y ^ k) *
        (z ^ n / TauCeti.qPochhammer q q n) =
      (QAnalogue.qBinom q n k / TauCeti.qPochhammer q q n) *
        (v ^ (n.choose 2) * u ^ (k.choose 2) * x ^ (n - k) * y ^ k * z ^ n) by ring,
    qBinom_div_qPochhammer' hq hkn, ← hch, ← hzn, mul_pow u v, pow_add v, pow_add v,
    mul_pow y z, mul_pow (v ^ k * x) z, mul_pow (v ^ k) x, ← pow_mul v k (n - k),
    div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- `HasSum` form of Theorem `theo_v_gen_func` (`cimart.tex:803-816`). -/
theorem hasSum_theo_v_gen_func {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜)
    {q u v : 𝕜} (hq : ‖q‖ < 1) (hvxz : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖x * z‖ < 1))
    (huvyz : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖y * z‖ < 1)) :
    HasSum (fun n : ℕ ↦
        v ^ (n.choose 2) * deformedHomogPoly x y u q n * (z ^ n / TauCeti.qPochhammer q q n))
      (∑' k : ℕ, (u * v) ^ (k.choose 2) * ((y * z) ^ k / TauCeti.qPochhammer q q k) *
        QCalculus.deformedQExp q v (v ^ k * x * z)) := by
  have hF := summable_theoVGenFuncTerm_prod x y z hq hvxz huvyz
  have hdiag := hasSum_diag_of_summable_prod hF
  have hcol : ∀ k : ℕ, (∑' m : ℕ, theoVGenFuncTerm x y z q u v k m) =
      (u * v) ^ (k.choose 2) * ((y * z) ^ k / TauCeti.qPochhammer q q k) *
        QCalculus.deformedQExp q v (v ^ k * x * z) := fun k ↦ by
    dsimp only [theoVGenFuncTerm]
    rw [tsum_mul_left, ← QCalculus.deformedQExp_eq_tsum, QCalculus.deformedQExpTerm_def]
  simp_rw [hcol] at hdiag
  exact hdiag.congr_fun fun n ↦ (sum_range_theoVGenFuncTerm_eq hq n).symm

/-- Summability of the left-hand series in Theorem `theo_v_gen_func` (`cimart.tex:803-816`). -/
theorem summable_theo_v_gen_func {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜)
    {q u v : 𝕜} (hq : ‖q‖ < 1) (hvxz : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖x * z‖ < 1))
    (huvyz : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖y * z‖ < 1)) :
    Summable fun n : ℕ ↦
      v ^ (n.choose 2) * deformedHomogPoly x y u q n * (z ^ n / TauCeti.qPochhammer q q n) :=
  (hasSum_theo_v_gen_func x y z hq hvxz huvyz).summable

/-- Generating function for $v^{\binom{n}{2}} \mathrm{R}_n(x, y; u \mid q) \frac{z^n}{(q; q)_n}$
(`cimart.tex:803-816`, `theo_v_gen_func`). -/
theorem theo_v_gen_func {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜) {q u v : 𝕜}
    (hq : ‖q‖ < 1) (hvxz : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖x * z‖ < 1))
    (huvyz : ‖u * v‖ < 1 ∨ (‖u * v‖ ≤ 1 ∧ ‖y * z‖ < 1)) :
    (∑' n : ℕ,
        v ^ (n.choose 2) * deformedHomogPoly x y u q n * (z ^ n / TauCeti.qPochhammer q q n)) =
      ∑' k : ℕ, (u * v) ^ (k.choose 2) * ((y * z) ^ k / TauCeti.qPochhammer q q k) *
        QCalculus.deformedQExp q v (v ^ k * x * z) :=
  (hasSum_theo_v_gen_func x y z hq hvxz huvyz).tsum_eq

private lemma coro5_prod_summable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜)
    {q v : 𝕜} (hq : ‖q‖ < 1) (hv0 : v ≠ 0) (hv : ‖v‖ < 1) (hyz : ‖y * z‖ < 1) :
    Summable (Function.uncurry (theoVGenFuncTerm x y z q v⁻¹ v)) :=
  summable_theoVGenFuncTerm_prod x y z hq (Or.inl hv)
    (Or.inr ⟨by rw [inv_mul_cancel₀ hv0, norm_one], hyz⟩)

private lemma summable_coro5_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜)
    {q v : 𝕜} (hq : ‖q‖ < 1) (hv0 : v ≠ 0) (hv : ‖v‖ < 1) (hyz : ‖y * z‖ < 1) :
    Summable fun n : ℕ ↦ v ^ (n.choose 2) * ((x * z) ^ n / TauCeti.qPochhammer q q n) *
      (TauCeti.qPochhammerInf (v ^ n * y * z) q)⁻¹ := by
  have hF := coro5_prod_summable x y z hq hv0 hv hyz
  have hfib := hF.prod_symm.hasSum.prod_fiberwise
    (fun m ↦ (hF.prod_symm.prod_factor m).hasSum)
  refine hfib.summable.congr fun n ↦ ?_
  have hvn_yz : ‖v ^ n * y * z‖ < 1 := by
    rw [mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv.le)).trans_lt hyz
  have hterm : (fun k : ℕ ↦ theoVGenFuncTerm x y z q v⁻¹ v k n) = fun k ↦
      (v ^ (n.choose 2) * ((x * z) ^ n / TauCeti.qPochhammer q q n)) *
        ((v ^ n * y * z) ^ k / TauCeti.qPochhammer q q k) := by
    ext k
    dsimp only [theoVGenFuncTerm]
    rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def, inv_mul_cancel₀ hv0,
      one_pow, one_mul, mul_pow (v ^ k * x) z, mul_pow (v ^ k) x, mul_pow (v ^ n * y) z,
      mul_pow (v ^ n) y, ← pow_mul v k n, ← pow_mul v n k, mul_comm k n, mul_pow x z]
    ring
  change (∑' k : ℕ, theoVGenFuncTerm x y z q v⁻¹ v k n) = _
  rw [hterm, tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq hvn_yz, one_div]

/-- Corollary 5 (`cimart.tex:818-831`, `coro5`): specialization $u = v^{-1}$ for $v \ne 0$,
$\lVert v \rVert < 1$, and $\lVert y z \rVert < 1$. -/
theorem coro5 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜) {q v : 𝕜}
    (hq : ‖q‖ < 1) (hv0 : v ≠ 0) (hv : ‖v‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∑' n : ℕ, v ^ (n.choose 2) * deformedHomogPoly x y v⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, v ^ (n.choose 2) * ((x * z) ^ n / TauCeti.qPochhammer q q n) *
        (TauCeti.qPochhammerInf (v ^ n * y * z) q)⁻¹ := by
  have hF := coro5_prod_summable x y z hq hv0 hv hyz
  rw [theo_v_gen_func x y z hq (Or.inl hv)
    (Or.inr ⟨by rw [inv_mul_cancel₀ hv0, norm_one], hyz⟩)]
  have h1 : (∑' k : ℕ, (v⁻¹ * v) ^ (k.choose 2) * ((y * z) ^ k / TauCeti.qPochhammer q q k) *
      QCalculus.deformedQExp q v (v ^ k * x * z)) =
      ∑' k : ℕ, ∑' n : ℕ, theoVGenFuncTerm x y z q v⁻¹ v k n := tsum_congr fun k ↦ by
    dsimp only [theoVGenFuncTerm]
    rw [QCalculus.deformedQExp_eq_tsum, tsum_mul_left, QCalculus.deformedQExpTerm_def]
  have h2 : (∑' k : ℕ, ∑' n : ℕ, theoVGenFuncTerm x y z q v⁻¹ v k n) =
      ∑' n : ℕ, ∑' k : ℕ, theoVGenFuncTerm x y z q v⁻¹ v k n := hF.tsum_comm.symm
  rw [h1, h2]
  refine tsum_congr fun n ↦ ?_
  have hvn_yz : ‖v ^ n * y * z‖ < 1 := by
    rw [mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv.le)).trans_lt hyz
  have hterm : (fun k : ℕ ↦ theoVGenFuncTerm x y z q v⁻¹ v k n) = fun k ↦
      (v ^ (n.choose 2) * ((x * z) ^ n / TauCeti.qPochhammer q q n)) *
        ((v ^ n * y * z) ^ k / TauCeti.qPochhammer q q k) := by
    ext k
    dsimp only [theoVGenFuncTerm]
    rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def, inv_mul_cancel₀ hv0,
      one_pow, one_mul, mul_pow (v ^ k * x) z, mul_pow (v ^ k) x, mul_pow (v ^ n * y) z,
      mul_pow (v ^ n) y, ← pow_mul v k n, ← pow_mul v n k, mul_comm k n, mul_pow x z]
    ring
  rw [hterm, tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq hvn_yz, one_div]

/-- Identity `\label{eqn_qRq-}` (`cimart.tex:833-841`): specialization $v = q$, $u = q^{-1}$ of
`coro5`. -/
theorem eqn_qRq_inv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜) {q : 𝕜}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∑' n : ℕ, q ^ (n.choose 2) * deformedHomogPoly x y q⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (y * z) q)⁻¹ * QCalculus.phi11 (y * z) 0 q (-(x * z)) := by
  rw [coro5 x y z hq hq0 hq hyz, QCalculus.phi11_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hsplit := inv_qPochhammerInf_split_div' hq hyz n
  rw [show q ^ n * y * z = y * z * q ^ n by ring, hsplit, TauCeti.qPochhammer_zero_left, mul_one,
    neg_pow (x * z) n]
  calc
    q ^ n.choose 2 * ((x * z) ^ n / TauCeti.qPochhammer q q n) *
        (TauCeti.qPochhammer (y * z) q n / TauCeti.qPochhammerInf (y * z) q)
        = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) * (q ^ n.choose 2 * ((x * z) ^ n /
            TauCeti.qPochhammer q q n) * (TauCeti.qPochhammer (y * z) q n /
            TauCeti.qPochhammerInf (y * z) q)) := by rw [neg_one_pow_sq_self, one_mul]
    _ = _ := by ring

end TheoVGenFuncAndCoro5

section Coro5SquareAndSqrtCases

/-- Repaired $v = q^2$, $u = q^{-2}$, $z \mapsto q z$ corollary (`cimart.tex:843-873`) over any
complete normed field `𝕜` with $s_1^2 = q y z$ and $s_2^2 = q^2 y z$. -/
theorem theo_v_gen_func_sq_of_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y z : 𝕜) {q s1 s2 : 𝕜} (hs1 : s1 ^ 2 = q * y * z) (hs2 : s2 ^ 2 = q ^ 2 * y * z)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hqyz : ‖q * y * z‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) * deformedHomogPoly x y (q ^ 2)⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (q * y * z) q)⁻¹ *
        QCalculus.basicHypergeom ![s1, -s1, s2, -s2] ![0, 0, 0, 0, 0] q (q * x * z) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hc := coro5 x y (q * z) hq (pow_ne_zero 2 hq0) hq2
    (by rwa [show y * (q * z) = q * y * z by ring])
  have hlhs : (∑' n : ℕ, (q ^ 2) ^ (n.choose 2) * deformedHomogPoly x y (q ^ 2)⁻¹ q n *
      ((q * z) ^ n / TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, q ^ (n ^ 2) * deformedHomogPoly x y (q ^ 2)⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n) := tsum_congr fun n ↦ by
    rw [← pow_mul, mul_pow, ← two_mul_choose_two_add' n, pow_add]
    ring
  rw [hlhs] at hc
  rw [hc, QCalculus.basicHypergeom_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hsplit := inv_qPochhammerInf_split_div' hq hqyz (2 * m)
  rw [show q * y * z * q ^ (2 * m) = (q ^ 2) ^ m * y * (q * z) by
    rw [← pow_mul]; ring] at hsplit
  have hpoch := QCalculus.qPochhammer_two_mul_of_sq (a := q * y * z) (q := q) (u := s1) (v := s2)
    hs1 (by rw [hs2]; ring) m
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_four, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, TauCeti.qPochhammer_zero_left,
    mul_one, show ((1 : ℤ) + (5 : ℕ) - (4 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hsplit, ← hpoch, neg_one_mul_pow_choose_two_sq, pow_mul q 2 (m.choose 2),
    mul_pow (q * x) z, mul_pow q x, mul_pow x (q * z), mul_pow q z]
  ring

/-- Repaired $v = q^2$, $u = q^{-2}$, $z \mapsto q z$ corollary (`cimart.tex:843-873`) over
$\mathbb{C}$. -/
theorem theo_v_gen_func_sq (x y z : ℂ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hqyz : ‖q * y * z‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) * deformedHomogPoly x y (q ^ 2)⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (q * y * z) q)⁻¹ *
        QCalculus.basicHypergeom
          ![(q * y * z) ^ (1 / 2 : ℂ), -((q * y * z) ^ (1 / 2 : ℂ)),
            (q ^ 2 * y * z) ^ (1 / 2 : ℂ), -((q ^ 2 * y * z) ^ (1 / 2 : ℂ))]
          ![0, 0, 0, 0, 0] q (q * x * z) :=
  theo_v_gen_func_sq_of_sq x y z (cpow_half_sq' (q * y * z)) (cpow_half_sq' (q ^ 2 * y * z))
    hq0 hq hqyz

/-- Disproof of the literal `v = q^2, u = q^{-2}, z ↦ q z` corollary (`cimart.tex:845-854` and
`cimart.tex:865-871`, missing shift $q$ in $(y z; q)_\infty$ and $q^2 x z$ vs. $q x z$):
refutes both unshifted-$(y z)$ formulas at $(x, y, z, q) = (0, 1, 1/2, 1/2)$, and refutes the
`L852` $q^2 x z$ formula even with repaired $(q y z; q)_\infty^{-1}$ at $(1, 0, 1/2, 1/2)$. -/
theorem theo_v_gen_func_sq_cimart_false :
    (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) *
        deformedHomogPoly (0 : ℂ) 1 ((1 / 2 : ℂ) ^ 2)⁻¹ (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2))⁻¹ *
        QCalculus.basicHypergeom
          ![((1 : ℂ) * (1 / 2)) ^ (1 / 2 : ℂ), -(((1 : ℂ) * (1 / 2)) ^ (1 / 2 : ℂ)),
            ((1 : ℂ) * (1 / 2) * (1 / 2)) ^ (1 / 2 : ℂ),
            -(((1 : ℂ) * (1 / 2) * (1 / 2)) ^ (1 / 2 : ℂ))]
          ![0, 0, 0, 0, 0] (1 / 2) ((1 / 2 : ℂ) ^ 2 * 0 * (1 / 2)) ∧
    (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) *
        deformedHomogPoly (0 : ℂ) 1 ((1 / 2 : ℂ) ^ 2)⁻¹ (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2))⁻¹ *
        QCalculus.basicHypergeom
          ![((1 : ℂ) * (1 / 2)) ^ (1 / 2 : ℂ), -(((1 : ℂ) * (1 / 2)) ^ (1 / 2 : ℂ)),
            ((1 : ℂ) * (1 / 2) * (1 / 2)) ^ (1 / 2 : ℂ),
            -(((1 : ℂ) * (1 / 2) * (1 / 2)) ^ (1 / 2 : ℂ))]
          ![0, 0, 0, 0, 0] (1 / 2) ((1 / 2 : ℂ) * 0 * (1 / 2)) ∧
    (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) *
        deformedHomogPoly (1 : ℂ) 0 ((1 / 2 : ℂ) ^ 2)⁻¹ (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 0 * (1 / 2)) (1 / 2))⁻¹ *
        QCalculus.basicHypergeom
          ![((1 / 2 : ℂ) * 0 * (1 / 2)) ^ (1 / 2 : ℂ),
            -(((1 / 2 : ℂ) * 0 * (1 / 2)) ^ (1 / 2 : ℂ)),
            ((1 / 2 : ℂ) ^ 2 * 0 * (1 / 2)) ^ (1 / 2 : ℂ),
            -(((1 / 2 : ℂ) ^ 2 * 0 * (1 / 2)) ^ (1 / 2 : ℂ))]
          ![0, 0, 0, 0, 0] (1 / 2) ((1 / 2 : ℂ) ^ 2 * 1 * (1 / 2)) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hLHS : (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) *
        deformedHomogPoly (0 : ℂ) 1 ((1 / 2 : ℂ) ^ 2)⁻¹ (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) =
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2))⁻¹ := by
    have h := theo_v_gen_func_sq (0 : ℂ) 1 (1 / 2) (by norm_num) hq (by norm_num)
    rw [show (1 / 2 : ℂ) * 1 * (1 / 2) = 1 / 4 by norm_num] at h
    simpa only [mul_zero, zero_mul, basicHypergeom_zero_right', mul_one] using h
  have h14_ne : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h12 : (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2))⁻¹ ≠
      (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2))⁻¹ := by
    have hsh : TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2) =
        (1 / 2 : ℂ) * TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) := by
      rw [one_mul, TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 2 : ℂ)]; norm_num
    rw [hsh, mul_inv]
    intro heq
    have h2 : (1 : ℂ) = (1 / 2 : ℂ)⁻¹ := by
      calc (1 : ℂ) = TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
            (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2))⁻¹ := (mul_inv_cancel₀ h14_ne).symm
        _ = TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
            ((1 / 2 : ℂ)⁻¹ * (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2))⁻¹) := by rw [← heq]
        _ = (1 / 2 : ℂ)⁻¹ := by rw [mul_left_comm, mul_inv_cancel₀ h14_ne, mul_one]
    norm_num at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hLHS]; simp only [mul_zero, zero_mul, basicHypergeom_zero_right', mul_one]; exact h12
  · rw [hLHS]; simp only [mul_zero, zero_mul, basicHypergeom_zero_right', mul_one]; exact h12
  · have hLHS3 := theo_v_gen_func_sq (1 : ℂ) 0 (1 / 2) (by norm_num) hq (by norm_num)
    simp only [mul_zero, zero_mul, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), neg_zero,
      TauCeti.qPochhammerInf_zero_left, inv_one, one_mul, mul_one] at hLHS3 ⊢
    rw [hLHS3, show (1 / 2 : ℂ) * (1 / 2) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) ^ 2 * (1 / 2) = ((1 / 8 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    have hv4 : ![(0 : ℂ), 0, 0, 0] = fun i ↦ ((![(0 : ℝ), 0, 0, 0] i : ℝ) : ℂ) := by
      ext i; fin_cases i <;> simp
    have hv5 : ![(0 : ℂ), 0, 0, 0, 0] = fun j ↦ ((![(0 : ℝ), 0, 0, 0, 0] j : ℝ) : ℂ) := by
      ext j; fin_cases j <;> simp
    rw [hv5, hv4, ofReal_basicHypergeom, ofReal_basicHypergeom]
    have hqR : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hb : ∀ j : Fin 5, ∀ k : ℕ, ![(0 : ℝ), 0, 0, 0, 0] j * (1 / 2 : ℝ) ^ k ≠ 1 :=
      fun j _ ↦ by fin_cases j <;> simp
    have hs1 := QCalculus.summable_basicHypergeomTerm_of_le (r := 4) (s := 5) (by omega)
      ![0, 0, 0, 0] hqR hb (1 / 8)
    have hs2 := QCalculus.summable_basicHypergeomTerm_of_le (r := 4) (s := 5) (by omega)
      ![0, 0, 0, 0] hqR hb (1 / 4)
    have hterm : ∀ (z : ℝ) (k : ℕ),
        QCalculus.basicHypergeomTerm ![(0 : ℝ), 0, 0, 0] ![0, 0, 0, 0, 0] (1 / 2) z k =
          (1 / 2 : ℝ) ^ (2 * k.choose 2) / TauCeti.qPochhammer (1 / 2) (1 / 2) k * z ^ k := by
      intro z k
      rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_four, Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
        TauCeti.qPochhammer_zero_left, mul_one,
        show ((1 : ℤ) + (5 : ℕ) - (4 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        neg_one_mul_pow_choose_two_sq]
      ring
    have hlt : QCalculus.basicHypergeom ![(0 : ℝ), 0, 0, 0] ![0, 0, 0, 0, 0] (1 / 2) (1 / 8) <
        QCalculus.basicHypergeom ![(0 : ℝ), 0, 0, 0] ![0, 0, 0, 0, 0] (1 / 2) (1 / 4) := by
      rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def]
      refine hs1.tsum_lt_tsum (fun k ↦ ?_) (i := 1) ?_ hs2 <;> rw [hterm, hterm]
      · have hqp := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num) k
        gcongr; norm_num
      · simp [TauCeti.qPochhammer_one]; norm_num
    exact fun h ↦ hlt.ne' (Complex.ofReal_injective h)

private lemma theo_v_gen_func_sqrt_even_term {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y z : 𝕜) {q sqq : 𝕜} (hsq : sqq ^ 2 = q) (hq : ‖q‖ < 1) (hyz : ‖y * z‖ < 1) (k : ℕ) :
    sqq ^ ((2 * k).choose 2) * ((x * z) ^ (2 * k) / TauCeti.qPochhammer q q (2 * k)) *
        (TauCeti.qPochhammerInf (sqq ^ (2 * k) * y * z) q)⁻¹ =
      (TauCeti.qPochhammerInf (y * z) q)⁻¹ *
        QCalculus.basicHypergeomTerm ![y * z, 0] ![sqq, -sqq, -q] q (sqq * x ^ 2 * z ^ 2) k := by
  have hsplit := inv_qPochhammerInf_split_div' hq hyz k
  rw [show sqq ^ (2 * k) = q ^ k by rw [pow_mul, hsq],
    show q ^ k * y * z = y * z * q ^ k by ring, hsplit,
    QCalculus.qPochhammer_two_mul_of_sq (a := q) (q := q) (u := sqq) (v := q) hsq (sq q) k,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (3 : ℕ) - (2 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    neg_one_mul_pow_choose_two_sq]
  rw [choose_two_two_mul, pow_add,
    show sqq ^ (4 * k.choose 2) = q ^ (2 * k.choose 2) by
      rw [show 4 * k.choose 2 = 2 * (2 * k.choose 2) by ring, pow_mul, hsq],
    mul_pow (sqq * x ^ 2) (z ^ 2), mul_pow sqq (x ^ 2), ← pow_mul x 2, ← pow_mul z 2,
    mul_pow x z (2 * k)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma theo_v_gen_func_sqrt_odd_term {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y z : 𝕜) {q sqq : 𝕜} (hsq : sqq ^ 2 = q) (hq : ‖q‖ < 1) (hsqyz : ‖sqq * y * z‖ < 1)
    (k : ℕ) :
    sqq ^ ((2 * k + 1).choose 2) *
        ((x * z) ^ (2 * k + 1) / TauCeti.qPochhammer q q (2 * k + 1)) *
        (TauCeti.qPochhammerInf (sqq ^ (2 * k + 1) * y * z) q)⁻¹ =
      x * z / ((1 - q) * TauCeti.qPochhammerInf (sqq * y * z) q) *
        QCalculus.basicHypergeomTerm ![sqq * y * z, 0] ![q * sqq, -(q * sqq), -q] q
          (q * sqq * x ^ 2 * z ^ 2) k := by
  have hsplit := inv_qPochhammerInf_split_div' hq hsqyz k
  have hq2_fac : TauCeti.qPochhammer q q (2 * k + 1) = (1 - q) * (TauCeti.qPochhammer q q k *
      TauCeti.qPochhammer (-q) q k * TauCeti.qPochhammer (q * sqq) q k *
      TauCeti.qPochhammer (-(q * sqq)) q k) := by
    rw [TauCeti.qPochhammer_succ_left q q (2 * k),
      QCalculus.qPochhammer_two_mul_of_sq (a := q * q) (q := q) (u := q) (v := q * sqq)
        (sq q) (by rw [mul_pow, hsq]; ring) k]
  rw [show sqq ^ (2 * k + 1) = sqq * q ^ k by rw [pow_succ', pow_mul, hsq],
    show sqq * q ^ k * y * z = sqq * y * z * q ^ k by ring, hsplit, hq2_fac,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (3 : ℕ) - (2 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    neg_one_mul_pow_choose_two_sq]
  rw [choose_two_two_mul_add_one, pow_add,
    show sqq ^ (4 * k.choose 2) = q ^ (2 * k.choose 2) by
      rw [show 4 * k.choose 2 = 2 * (2 * k.choose 2) by ring, pow_mul, hsq],
    show sqq ^ (3 * k) = (q * sqq) ^ k by
      rw [mul_pow, show 3 * k = 2 * k + k by ring, pow_add, pow_mul, hsq],
    mul_pow (q * sqq * x ^ 2) (z ^ 2), mul_pow (q * sqq) (x ^ 2), ← pow_mul x 2,
    ← pow_mul z 2, pow_succ' (x * z) (2 * k), mul_pow x z (2 * k)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Repaired $v = \mathrm{sqq}$, $u = \mathrm{sqq}^{-1}$ corollary (`cimart.tex:875-924`) over any
complete normed field `𝕜` with `sqq ^ 2 = q`. -/
theorem theo_v_gen_func_sqrt_of_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜)
    {q sqq : 𝕜} (hsq : sqq ^ 2 = q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∑' n : ℕ, sqq ^ (n.choose 2) * deformedHomogPoly x y sqq⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (y * z) q)⁻¹ *
          QCalculus.basicHypergeom ![y * z, 0] ![sqq, -sqq, -q] q (sqq * x ^ 2 * z ^ 2) +
        x * z / ((1 - q) * TauCeti.qPochhammerInf (sqq * y * z) q) *
          QCalculus.basicHypergeom ![sqq * y * z, 0] ![q * sqq, -(q * sqq), -q] q
            (q * sqq * x ^ 2 * z ^ 2) := by
  have hsq_ne : sqq ≠ 0 := fun h ↦ hq0 (by rw [← hsq, h, zero_pow two_ne_zero])
  have hsq_lt : ‖sqq‖ < 1 := norm_sq_lt_one_imp_norm_lt_one hsq hq
  have hsqyz : ‖sqq * y * z‖ < 1 := by
    rw [mul_assoc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hsq_lt.le).trans_lt hyz
  rw [coro5 x y z hq hsq_ne hsq_lt hyz]
  let f : ℕ → 𝕜 := fun n ↦ sqq ^ (n.choose 2) * ((x * z) ^ n / TauCeti.qPochhammer q q n) *
    (TauCeti.qPochhammerInf (sqq ^ n * y * z) q)⁻¹
  have hs := summable_coro5_rhs x y z hq hsq_ne hsq_lt hyz
  have he : Summable fun k : ℕ ↦ f (2 * k) := hs.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun k : ℕ ↦ f (2 * k + 1) := hs.comp_injective (fun _ _ h ↦ by omega)
  change (∑' n : ℕ, f n) = _
  rw [← tsum_even_add_odd he ho, QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def,
    ← tsum_mul_left, ← tsum_mul_left,
    tsum_congr (theo_v_gen_func_sqrt_even_term x y z hsq hq hyz),
    tsum_congr (theo_v_gen_func_sqrt_odd_term x y z hsq hq hsqyz)]

/-- Repaired $v = \sqrt{q}$, $u = \sqrt{q}^{-1}$ corollary (`cimart.tex:909-922`) over $\mathbb{C}$
(with $\mathrm{sqq} = q^{1/2}$). -/
theorem theo_v_gen_func_sqrt (x y z : ℂ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hyz : ‖y * z‖ < 1) :
    let sqq : ℂ := q ^ (1 / 2 : ℂ)
    (∑' n : ℕ, sqq ^ (n.choose 2) * deformedHomogPoly x y sqq⁻¹ q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      (TauCeti.qPochhammerInf (y * z) q)⁻¹ *
          QCalculus.basicHypergeom ![y * z, 0] ![sqq, -sqq, -q] q (sqq * x ^ 2 * z ^ 2) +
        x * z / ((1 - q) * TauCeti.qPochhammerInf (sqq * y * z) q) *
          QCalculus.basicHypergeom ![sqq * y * z, 0] ![q * sqq, -(q * sqq), -q] q
            (q * sqq * x ^ 2 * z ^ 2) :=
  theo_v_gen_func_sqrt_of_sq x y z (cpow_half_sq' q) hq0 hq hyz

/-- Disproof of the literal ${}_3\phi_4$ statement (`cimart.tex:879-892`) at
$(x, y, z, q) = (1, 1, 1/2, 1/4)$. -/
theorem theo_v_gen_func_sqrt_cimart_false :
    let sqq : ℂ := (1 / 4 : ℂ) ^ (1 / 2 : ℂ)
    (∑' n : ℕ, sqq ^ (n.choose 2) *
        deformedHomogPoly (1 : ℂ) 1 (((1 / 4 : ℂ)⁻¹) ^ (1 / 2 : ℂ)) (1 / 4) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 4) (1 / 4) n)) ≠
      (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 4))⁻¹ *
        QCalculus.basicHypergeom ![0, 0, 0] ![sqq, -sqq, -(1 / 4 : ℂ), 1 * (1 / 2)] (1 / 4)
          (sqq * (1 : ℂ) ^ 2 * (1 / 2) ^ 2) +
      (1 : ℂ) * (1 / 2) /
        ((1 - (1 / 4 : ℂ)) * TauCeti.qPochhammerInf (sqq * (1 * (1 / 2))) (1 / 4)) *
        QCalculus.basicHypergeom ![0, 0, 0]
          ![(1 / 4 : ℂ) * sqq, -((1 / 4 : ℂ) * sqq), -(1 / 4 : ℂ), sqq * (1 * (1 / 2))] (1 / 4)
          ((1 / 4 : ℂ) * sqq * (1 : ℂ) ^ 2 * (1 / 2) ^ 2) := by
  have hsqq : (1 / 4 : ℂ) ^ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
  have husqq : ((1 / 4 : ℂ)⁻¹) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (1 / 4 : ℂ)⁻¹ = ((4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
    norm_num
  have hqR : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hp1 := phi23_zero_lt_phi34 (a := (1 / 2 : ℝ)) (b1 := 1 / 2) (b2 := -(1 / 2)) (b3 := -(1 / 4))
    (q := 1 / 4) (z := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hqR (by norm_num)
  have hp2 := phi23_zero_lt_phi34 (a := (1 / 4 : ℝ)) (b1 := 1 / 8) (b2 := -(1 / 8)) (b3 := -(1 / 4))
    (q := 1 / 4) (z := 1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hqR (by norm_num)
  have hinf1 : 0 < (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4))⁻¹ := inv_pos.mpr
    (qPochhammerInf_real_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hqR)
  have hinf2 : 0 < (1 / 2 : ℝ) / ((1 - 1 / 4) * TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) := by
    have hp := qPochhammerInf_real_pos (a := (1 / 4 : ℝ)) (q := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hqR
    positivity
  have hreal_lt :
      (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4))⁻¹ *
          QCalculus.basicHypergeom ![1 / 2, 0] ![1 / 2, -(1 / 2), -(1 / 4)] (1 / 4) (1 / 8) +
        (1 / 2 : ℝ) / ((1 - 1 / 4) * TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) *
          QCalculus.basicHypergeom ![1 / 4, 0] ![1 / 8, -(1 / 8), -(1 / 4)] (1 / 4) (1 / 32) <
      (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4))⁻¹ *
          QCalculus.basicHypergeom ![0, 0, 0] ![1 / 2, -(1 / 2), -(1 / 4), 1 / 2] (1 / 4) (1 / 8) +
        (1 / 2 : ℝ) / ((1 - 1 / 4) * TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) *
          QCalculus.basicHypergeom ![0, 0, 0] ![1 / 8, -(1 / 8), -(1 / 4), 1 / 4] (1 / 4)
            (1 / 32) := by
    linarith [mul_lt_mul_of_pos_left hp1 hinf1, mul_lt_mul_of_pos_left hp2 hinf2]
  have liftB : ∀ {r s : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ) (z : ℝ)
      (a' : Fin r → ℂ) (b' : Fin s → ℂ) (z' : ℂ),
      (∀ i, (a i : ℂ) = a' i) → (∀ j, (b j : ℂ) = b' j) → (z : ℂ) = z' →
      QCalculus.basicHypergeom a' b' (1 / 4) z' =
        ((QCalculus.basicHypergeom a b (1 / 4) z : ℝ) : ℂ) := by
    intro r s a b z a' b' z' ha hb hz
    rw [show a' = fun i ↦ (a i : ℂ) from funext fun i ↦ (ha i).symm,
      show b' = fun j ↦ (b j : ℂ) from funext fun j ↦ (hb j).symm,
      ← hz, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ofReal_basicHypergeom]
  have hL := theo_v_gen_func_sqrt (1 : ℂ) 1 (1 / 2) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hL ⊢
  rw [hsqq, husqq]
  rw [hsqq, show (1 / 2 : ℂ)⁻¹ = 2 by norm_num] at hL
  simp only [one_mul, one_pow, mul_one] at hL ⊢
  rw [hL]
  have hB1 := liftB ![1 / 2, 0] ![1 / 2, -(1 / 2), -(1 / 4)] (1 / 8)
    ![1 / 2, 0] ![1 / 2, -(1 / 2), -(1 / 4)] ((1 / 2 : ℂ) * (1 / 2) ^ 2)
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hB2 := liftB ![1 / 4, 0] ![1 / 8, -(1 / 8), -(1 / 4)] (1 / 32)
    ![(1 / 2 : ℂ) * (1 / 2), 0]
    ![(1 / 4 : ℂ) * (1 / 2), -((1 / 4 : ℂ) * (1 / 2)), -(1 / 4 : ℂ)]
    ((1 / 4 : ℂ) * (1 / 2) * (1 / 2) ^ 2)
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hB3 := liftB ![0, 0, 0] ![1 / 2, -(1 / 2), -(1 / 4), 1 / 2] (1 / 8)
    ![0, 0, 0] ![1 / 2, -(1 / 2), -(1 / 4 : ℂ), 1 / 2] ((1 / 2 : ℂ) * (1 / 2) ^ 2)
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hB4 := liftB ![0, 0, 0] ![1 / 8, -(1 / 8), -(1 / 4), 1 / 4] (1 / 32)
    ![0, 0, 0] ![(1 / 4 : ℂ) * (1 / 2), -((1 / 4 : ℂ) * (1 / 2)), -(1 / 4 : ℂ),
      (1 / 2 : ℂ) * (1 / 2)] ((1 / 4 : ℂ) * (1 / 2) * (1 / 2) ^ 2)
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hP1 : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) =
      ((TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← ofReal_qPochhammerInf hqR]
  have hP2 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2)) (1 / 4) =
      ((TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) * (1 / 2) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← ofReal_qPochhammerInf hqR]
  rw [hB1, hB2, hB3, hB4, hP1, hP2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 - (1 / 4 : ℂ)) = ((1 - 1 / 4 : ℝ) : ℂ) by norm_num]
  exact_mod_cast hreal_lt.ne

end Coro5SquareAndSqrtCases

section Coro6GeneralizedQBinomial

/-- Corollary 6 (`cimart.tex:928-932`, `coro6`, Generalized $q$-binomial theorem): specialization
$v = 1$ of `theo_v_gen_func`. -/
theorem coro6 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y u t : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (hxt : ‖x * t‖ < 1) (huyt : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * t‖ < 1)) :
    (∑' n : ℕ, deformedHomogPoly x y u q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      QCalculus.deformedQExp q u (y * t) / TauCeti.qPochhammerInf (x * t) q := by
  have h := theo_v_gen_func x y t hq (Or.inr ⟨norm_one.le, hxt⟩)
    (by simpa only [mul_one] using huyt)
  simp only [one_pow, one_mul, mul_one, QCalculus.deformedQExp_one_mid hq hxt,
    tsum_mul_right] at h
  simp_rw [← QCalculus.deformedQExpTerm_def] at h
  rwa [← QCalculus.deformedQExp_eq_tsum, ← div_eq_mul_inv] at h

/-- Bullet 1 of `coro6` (`cimart.tex:938-941`): generating function of the classical univariate
Rogers--Szegő polynomials $\mathrm{h}_n(x \mid q)$. -/
theorem coro6_rogersSzegoUnivar {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x t : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hxt : ‖x * t‖ < 1) :
    (∑' n : ℕ, rogersSzegoUnivar x q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      1 / (TauCeti.qPochhammerInf t q * TauCeti.qPochhammerInf (x * t) q) := by
  have h := coro6 1 x 1 t hq (by simpa only [one_mul] using ht) (Or.inr ⟨norm_one.le, hxt⟩)
  simp only [one_mul, QCalculus.deformedQExp_one_mid hq hxt] at h
  have hterm : ∀ n : ℕ, rogersSzegoUnivar x q n = deformedHomogPoly 1 x 1 q n := fun n ↦ by
    rw [rogersSzegoUnivar_eq_rogersSzego, deformedHomogPoly_one_mid]
  simp_rw [hterm]
  rw [h, div_eq_mul_inv, mul_comm, one_div, mul_inv]

/-- Bullet 2 of `coro6` (`cimart.tex:943-946`): generating function of the Cauchy polynomials
$\mathrm{P}_n(x, y)$. -/
theorem coro6_cauchyPoly {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y t : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (hxt : ‖x * t‖ < 1) :
    (∑' n : ℕ, cauchyPoly x y q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (y * t) q / TauCeti.qPochhammerInf (x * t) q := by
  have h := coro6 x (-y) q t hq hxt (Or.inl hq)
  simp only [← cauchyPoly_eq_deformedHomogPoly] at h
  rwa [show (-y) * t = -(y * t) by ring, QCalculus.deformedQExp_self_mid hq] at h

/-- Intermediate `coro6` generating function for homogeneous Stieltjes--Wigert polynomials
$\mathrm{S}_n(x, y; q)$ in terms of `QCalculus.rogersRamanujanQExp`. -/
theorem coro6_stieltjesWigert_rogersRamanujanQExp {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hxt : ‖x * t‖ < 1) :
    (∑' n : ℕ, homogStieltjesWigert x y q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      QCalculus.rogersRamanujanQExp q (y * t) / TauCeti.qPochhammerInf (x * t) q := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h := coro6 x (q * y) (q ^ 2) t hq hxt (Or.inl hq2)
  have hterm : ∀ n : ℕ, homogStieltjesWigert x y q n = deformedHomogPoly x (q * y) (q ^ 2) q n :=
    homogStieltjesWigert_eq_deformedHomogPoly x y q
  simp_rw [hterm]
  rwa [show q * y * t = q * (y * t) by ring, ← QCalculus.rogersRamanujanQExp_def] at h

/-- Repaired first $\mathrm{S}_n$ formula of `coro6` (`cimart.tex:948-951`), replacing $(x y^{-1};
q)_\infty$ with $(x y; q)_\infty$ and connecting to `QCalculus.rogersRamanujan_first`. -/
theorem coro6_stieltjesWigert_one (x : ℂ) {y q : ℂ} (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hxy : ‖x * y‖ < 1) :
    (∑' n : ℕ, homogStieltjesWigert x y⁻¹ q n * (y ^ n / TauCeti.qPochhammer q q n)) =
        QCalculus.rogersRamanujanQExp q 1 / TauCeti.qPochhammerInf (x * y) q ∧
      QCalculus.rogersRamanujanQExp q 1 / TauCeti.qPochhammerInf (x * y) q =
        (TauCeti.qPochhammerInf (x * y) q * TauCeti.qPochhammerInf q (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  have h1 := coro6_stieltjesWigert_rogersRamanujanQExp x y⁻¹ y hq hxy
  rw [inv_mul_cancel₀ hy0] at h1
  refine ⟨h1, ?_⟩
  have hrr : QCalculus.rogersRamanujanQExp q 1 =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
    rw [QCalculus.rogersRamanujanQExp_eq_tsum, ← QCalculus.rogersRamanujan_first hq]
    exact tsum_congr fun n ↦ by rw [one_pow, one_div, div_eq_mul_inv]
  rw [hrr, div_eq_mul_inv, mul_inv, mul_comm, ← mul_assoc]
  simp only [mul_inv]

/-- Repaired second $\mathrm{S}_n$ formula of `coro6` (`cimart.tex:952-955`), replacing
$(x y^{-1}; q)_\infty$ with $(x y; q)_\infty$ and connecting to `QCalculus.rogersRamanujan_second`.
-/
theorem coro6_stieltjesWigert_q (x : ℂ) {y q : ℂ} (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hxy : ‖x * y‖ < 1) :
    (∑' n : ℕ, homogStieltjesWigert x (q * y⁻¹) q n * (y ^ n / TauCeti.qPochhammer q q n)) =
        QCalculus.rogersRamanujanQExp q q / TauCeti.qPochhammerInf (x * y) q ∧
      QCalculus.rogersRamanujanQExp q q / TauCeti.qPochhammerInf (x * y) q =
        (TauCeti.qPochhammerInf (x * y) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  have h1 := coro6_stieltjesWigert_rogersRamanujanQExp x (q * y⁻¹) y hq hxy
  rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one] at h1
  refine ⟨h1, ?_⟩
  have hrr : QCalculus.rogersRamanujanQExp q q =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
    rw [QCalculus.rogersRamanujanQExp_eq_tsum, ← QCalculus.rogersRamanujan_second hq]
    exact tsum_congr fun n ↦ by rw [mul_div_assoc', ← pow_add]
  rw [hrr, div_eq_mul_inv, mul_inv, mul_comm, ← mul_assoc]
  simp only [mul_inv]

/-- Disproof of the literal `coro6` $\mathrm{S}_n$ formulas (`cimart.tex:950, 954`, writing
$(x y^{-1}; q)_\infty$ instead of $(x y; q)_\infty$) at $q = 1/2$, $x = 1/4$, $y = 1/2$. -/
theorem coro6_stieltjesWigert_cimart_false :
    (∑' n : ℕ, homogStieltjesWigert (1 / 4 : ℂ) (1 / 2 : ℂ)⁻¹ (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      QCalculus.rogersRamanujanQExp (1 / 2 : ℂ) 1 /
        TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)⁻¹) (1 / 2) ∧
    (∑' n : ℕ, homogStieltjesWigert (1 / 4 : ℂ) (1 / 2 : ℂ)⁻¹ (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)⁻¹) (1 / 2) *
        TauCeti.qPochhammerInf (1 / 2) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 4) ((1 / 2) ^ 5))⁻¹ ∧
    (∑' n : ℕ, homogStieltjesWigert (1 / 4 : ℂ) ((1 / 2 : ℂ) * (1 / 2)⁻¹) (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      QCalculus.rogersRamanujanQExp (1 / 2 : ℂ) (1 / 2) /
        TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)⁻¹) (1 / 2) ∧
    (∑' n : ℕ, homogStieltjesWigert (1 / 4 : ℂ) ((1 / 2 : ℂ) * (1 / 2)⁻¹) (1 / 2) n *
        ((1 / 2 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)⁻¹) (1 / 2) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 2) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 3) ((1 / 2) ^ 5))⁻¹ := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq5 : ‖(1 / 2 : ℂ) ^ 5‖ < 1 := by norm_num
  have h18_ne : TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hsh : TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)⁻¹) (1 / 2) =
      (3 / 8 : ℂ) * TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) := by
    rw [show (1 / 4 : ℂ) * (1 / 2)⁻¹ = 1 / 2 by norm_num,
      TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 2 : ℂ),
      show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num,
      TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 4 : ℂ),
      show (1 / 4 : ℂ) * (1 / 2) = 1 / 8 by norm_num]
    ring
  obtain ⟨h1a, h1b⟩ := coro6_stieltjesWigert_one (1 / 4 : ℂ) (y := 1 / 2) (q := 1 / 2)
    hq (by norm_num) (by norm_num)
  obtain ⟨h2a, h2b⟩ := coro6_stieltjesWigert_q (1 / 4 : ℂ) (y := 1 / 2) (q := 1 / 2)
    hq (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℂ) * (1 / 2) = 1 / 8 by norm_num] at h1a h1b h2a h2b
  have h83 : ∀ {w : ℂ}, w ≠ 0 → w ≠ (8 / 3 : ℂ) * w :=
    fun hw h ↦ hw (by linear_combination -3 / 5 * h)
  have hne1 : QCalculus.rogersRamanujanQExp (1 / 2 : ℂ) 1 /
      TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) ≠ 0 := by
    rw [h1b]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero h18_ne
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num)))
  have hne2 : QCalculus.rogersRamanujanQExp (1 / 2 : ℂ) (1 / 2) /
      TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) ≠ 0 := by
    rw [h2b]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero h18_ne
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num)))
  have hdiv : ∀ a b : ℂ, a / ((3 / 8 : ℂ) * b) = (8 / 3 : ℂ) * (a / b) := fun _ _ ↦ by ring
  have hinv : ∀ a b c : ℂ, ((3 / 8 : ℂ) * a * b * c)⁻¹ = (8 / 3 : ℂ) * (a * b * c)⁻¹ :=
    fun a b c ↦ by rw [mul_assoc (3 / 8 : ℂ), mul_assoc (3 / 8 : ℂ), mul_inv]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1a, hsh, hdiv]; exact h83 hne1
  · rw [h1a, h1b, hsh, hinv]; exact h83 (h1b ▸ hne1)
  · rw [h2a, hsh, hdiv]; exact h83 hne2
  · rw [h2a, h2b, hsh, hinv]; exact h83 (h2b ▸ hne2)

/-- Bullet 4 of `coro6` (`cimart.tex:962-965`): generating function of the Exton polynomials
$\mathrm{E}_n(x, y; q)$ over $\mathbb{C}$. -/
theorem coro6_extonPoly (x y t : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hxt : ‖x * t‖ < 1) :
    (∑' n : ℕ, extonPoly x y q n * (t ^ n / TauCeti.qPochhammer q q n)) =
      QCalculus.extonQExp q (y * t) / TauCeti.qPochhammerInf (x * t) q := by
  have h := coro6 x y (q ^ (1 / 2 : ℂ)) t hq hxt (Or.inl (norm_cpow_half_lt_one' hq))
  have hex : ∀ n : ℕ, extonPoly x y q n = deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q n :=
    fun n ↦ by rw [extonPoly_def, deformedHomogPoly_def]
  simp_rw [hex]
  rwa [← QCalculus.extonQExp_def] at h

end Coro6GeneralizedQBinomial

section Coro7Alternating

private lemma deformedPhi11_zero_self_eq_phi01' {𝕜 : Type*} [NormedField 𝕜] (c q z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q q z = QCalculus.phi01 c q (-z) := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.phi01_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rw [neg_pow z n, div_eq_mul_inv, div_eq_mul_inv, ← h2, two_mul, pow_add]
  ring

private lemma deformedPhi11_zero_sq_eq_phi02' {𝕜 : Type*} [NormedField 𝕜] (c q z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q (q ^ 2) z =
      QCalculus.basicHypergeom ![] ![c, 0] q z := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_zero,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl,
    show ((1 : ℤ) + (2 : ℕ) - (0 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_one, zpow_natCast]
  rw [mul_pow, neg_one_pow_three, ← pow_mul, ← pow_mul,
    show n.choose 2 * 3 = 2 * n.choose 2 + n.choose 2 by ring, pow_add, div_eq_mul_inv]
  ring

private lemma deformedPhi11_zero_sq_eq_phi13' {𝕜 : Type*} [NormedField 𝕜] {q sqq c sc : 𝕜}
    (hsq : sqq ^ 2 = q) (hsc : sc ^ 2 = c) (z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![0] ![c] q sqq z =
      QCalculus.basicHypergeom ![0] ![sc, -sc, -sqq] sqq z := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl,
    show ((1 : ℤ) + (3 : ℕ) - (1 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_one, zpow_natCast]
  have hden : TauCeti.qPochhammer sqq sqq n *
      (TauCeti.qPochhammer sc sqq n * TauCeti.qPochhammer (-sc) sqq n *
        TauCeti.qPochhammer (-sqq) sqq n) =
      TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n := by
    calc TauCeti.qPochhammer sqq sqq n *
          (TauCeti.qPochhammer sc sqq n * TauCeti.qPochhammer (-sc) sqq n *
            TauCeti.qPochhammer (-sqq) sqq n)
        = (TauCeti.qPochhammer sc sqq n * TauCeti.qPochhammer (-sc) sqq n) *
            (TauCeti.qPochhammer sqq sqq n * TauCeti.qPochhammer (-sqq) sqq n) := by ring
      _ = TauCeti.qPochhammer (sc ^ 2) (sqq ^ 2) n *
            TauCeti.qPochhammer (sqq ^ 2) (sqq ^ 2) n := by
          rw [← QCalculus.qPochhammer_sq_sq sc sqq n, ← QCalculus.qPochhammer_sq_sq sqq sqq n]
      _ = TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n := by rw [hsc, hsq]
  rw [mul_pow, neg_one_pow_three, hden,
    show (sqq ^ n.choose 2) ^ 3 = sqq ^ n.choose 2 * q ^ n.choose 2 by
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, ← pow_mul, mul_comm _ 2, pow_mul, hsq],
    div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Corollary 7 (`cimart.tex:969-979`, `coro7`): specialization $v = q$, $z \mapsto -z$ of
`theo_v_gen_func`. -/
theorem coro7 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y u z : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (huvyz : ‖u * q‖ < 1 ∨ (‖u * q‖ ≤ 1 ∧ ‖y * z‖ < 1))
    (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * deformedHomogPoly x y u q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * z) q *
        QCalculus.deformedBasicHypergeom ![0] ![x * z] q u (y * z) := by
  have h := theo_v_gen_func x y (-z) hq (Or.inl hq)
    (by simpa only [mul_neg, norm_neg] using huvyz)
  have hlhs : (∑' n : ℕ, q ^ (n.choose 2) * deformedHomogPoly x y u q n *
      ((-z) ^ n / TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * deformedHomogPoly x y u q n *
        (z ^ n / TauCeti.qPochhammer q q n) := tsum_congr fun n ↦ by rw [neg_pow z n]; ring
  rw [hlhs] at h
  rw [h, QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsplit := qPochhammerInf_split_div' hq hxz k
  rw [show q ^ k * x * (-z) = -(x * z * q ^ k) by ring, QCalculus.deformedQExp_self_mid hq,
    hsplit, QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  rw [mul_pow u q, mul_neg, neg_pow (y * z) k]
  ring

/-- Bullet 1 of `coro7` (`cimart.tex:996-1005`): alternating generating function of
`QCalculus.rogersSzego`. -/
theorem coro7_rogersSzego {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * QCalculus.rogersSzego n q x y *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * z) q * QCalculus.phi11 0 (x * z) q (y * z) := by
  have h := coro7 x y 1 z hq (Or.inl (by simpa only [one_mul] using hq)) hxz
  simp only [deformedHomogPoly_one_mid, QCalculus.deformedBasicHypergeom_one_left] at h
  rwa [QCalculus.phi11_def]

/-- Repaired Bullet 2 of `coro7` (`cimart.tex:1007-1015`, replacing $-y z$ with $+y z$):
alternating generating function of the Cauchy polynomials $\mathrm{P}_n(x, y)$. -/
theorem coro7_cauchyPoly {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * cauchyPoly x y q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * z) q * QCalculus.phi01 (x * z) q (y * z) := by
  have hq2 : ‖q * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hq.le).trans_lt hq
  have h := coro7 x (-y) q z hq (Or.inl hq2) hxz
  simp only [← cauchyPoly_eq_deformedHomogPoly] at h
  rw [h, deformedPhi11_zero_self_eq_phi01', show -((-y) * z) = y * z by ring]

/-- Disproof of the sign `-y z` in `cimart.tex:1008-1015` (`coro7` bullet 2, $\mathrm{P}_n$) at
$(x, y, z, q) = (0, 1, 1/2, 1/2)$. -/
theorem coro7_cauchyPoly_cimart_false :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) * cauchyPoly 0 1 (1 / 2) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) (1 / 2) *
        QCalculus.phi01 ((0 : ℝ) * (1 / 2)) (1 / 2) (-(1 * (1 / 2))) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hL : (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) * cauchyPoly 0 1 (1 / 2) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) =
      QCalculus.phi01 (0 : ℝ) (1 / 2) (1 / 2) := by
    have hc := coro7_cauchyPoly (0 : ℝ) 1 (1 / 2) hq (fun _ ↦ by simp)
    simpa only [zero_mul, one_mul, TauCeti.qPochhammerInf_zero_left] using hc
  have hR : TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) (1 / 2) *
        QCalculus.phi01 ((0 : ℝ) * (1 / 2)) (1 / 2) (-(1 * (1 / 2))) =
      QCalculus.phi01 (0 : ℝ) (1 / 2) (-(1 / 2)) := by
    simp only [zero_mul, one_mul, TauCeti.qPochhammerInf_zero_left]
  rw [hL, hR]
  have hb : ∀ j : Fin 1, ∀ k : ℕ, ![(0 : ℝ)] j * (1 / 2 : ℝ) ^ k ≠ 1 := fun j _ ↦ by
    fin_cases j; simp
  have hs_pos := QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 1) (by omega) ![] hq hb
    (1 / 2 : ℝ)
  have hs_neg := QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 1) (by omega) ![] hq hb
    (-(1 / 2 : ℝ))
  have hterm : ∀ (z : ℝ) (k : ℕ),
      QCalculus.basicHypergeomTerm ![] ![(0 : ℝ)] (1 / 2) z k =
        (1 / 2 : ℝ) ^ (2 * k.choose 2) * z ^ k / TauCeti.qPochhammer (1 / 2) (1 / 2) k := by
    intro z k
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (1 : ℕ) - (0 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      neg_one_mul_pow_choose_two_sq]
    ring
  have hge : (2 : ℝ) ≤ QCalculus.phi01 (0 : ℝ) (1 / 2) (1 / 2) := by
    rw [QCalculus.phi01_def, QCalculus.basicHypergeom_def]
    have hnn : ∀ k : ℕ, 0 ≤ QCalculus.basicHypergeomTerm ![] ![(0 : ℝ)] (1 / 2) (1 / 2) k := by
      intro k; rw [hterm]
      have hqp := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num) k
      positivity
    have hsum := hs_pos.sum_le_tsum (Finset.range 2) fun k _ ↦ hnn k
    have hval : (∑ k ∈ Finset.range 2,
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ)] (1 / 2) (1 / 2) k) = 2 := by
      simp [Finset.sum_range_succ, QCalculus.basicHypergeomTerm_def, TauCeti.qPochhammer_one]
      norm_num
    linarith
  have hle : QCalculus.phi01 (0 : ℝ) (1 / 2) (-(1 / 2)) ≤ 1 := by
    rw [QCalculus.phi01_def, QCalculus.basicHypergeom_def]
    have hpair : ∀ m : ℕ,
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ)] (1 / 2) (-(1 / 2)) (2 * m + 1) +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ)] (1 / 2) (-(1 / 2)) (2 * m + 2) ≤ 0 := by
      intro m
      rw [hterm, hterm]
      have hstep := half_choose_step (c := 2) (z := 1 / 2) (by norm_num) (n := 2 * m + 1) (by
        have hp1 : (1 / 2 : ℝ) ^ (2 * (2 * m + 1)) ≤ 1 / 4 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (show 2 ≤ 2 * (2 * m + 1) by omega)).trans_eq (by norm_num)
        have hp2 : (1 / 2 : ℝ) ^ (2 * m + 1 + 1) ≤ 1 / 4 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (show 2 ≤ 2 * m + 1 + 1 by omega)).trans_eq (by norm_num)
        rw [div_le_one (by linarith)]; linarith)
      rw [show (-(1 / 2 : ℝ)) ^ (2 * m + 1) = -((1 / 2 : ℝ) ^ (2 * m + 1)) by
          rw [neg_eq_neg_one_mul, mul_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
            neg_one_mul],
        show (-(1 / 2 : ℝ)) ^ (2 * m + 2) = (1 / 2 : ℝ) ^ (2 * m + 2) by
          rw [neg_eq_neg_one_mul, mul_pow, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul,
            neg_one_sq, one_pow, one_mul],
        show (1 / 2 : ℝ) ^ (2 * (2 * m + 1).choose 2) * -((1 / 2 : ℝ) ^ (2 * m + 1)) /
            TauCeti.qPochhammer (1 / 2) (1 / 2) (2 * m + 1) =
          -((1 / 2 : ℝ) ^ (2 * (2 * m + 1).choose 2) * (1 / 2 : ℝ) ^ (2 * m + 1) /
            TauCeti.qPochhammer (1 / 2) (1 / 2) (2 * m + 1)) by ring]
      linarith
    simpa only [QCalculus.basicHypergeomTerm_zero] using tsum_alternating_pair_le hs_neg hpair
  linarith

/-- Repaired Bullet 3 of `coro7` (`cimart.tex:1017-1025`, restoring $q$ in $q y z$ and correcting
${}_0\phi_2(0; x z, 0; \dots)$ to ${}_0\phi_2(-; x z, 0; q, q y z) =
{}_1\phi_3(0; x z, 0, 0; q, q y z)$): alternating generating function of $\mathrm{S}_n(x, y; q)$. -/
theorem coro7_stieltjesWigert {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * homogStieltjesWigert x y q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
        TauCeti.qPochhammerInf (x * z) q *
          QCalculus.basicHypergeom ![] ![x * z, 0] q (q * y * z) ∧
      TauCeti.qPochhammerInf (x * z) q *
          QCalculus.basicHypergeom ![] ![x * z, 0] q (q * y * z) =
        TauCeti.qPochhammerInf (x * z) q *
          QCalculus.basicHypergeom ![0] ![x * z, 0, 0] q (q * y * z) := by
  have hq3 : ‖q ^ 2 * q‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) hq.le).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
  have h := coro7 x (q * y) (q ^ 2) z hq (Or.inl hq3) hxz
  have hterm : ∀ n : ℕ, homogStieltjesWigert x y q n = deformedHomogPoly x (q * y) (q ^ 2) q n :=
    homogStieltjesWigert_eq_deformedHomogPoly x y q
  simp_rw [hterm]
  rw [h, deformedPhi11_zero_sq_eq_phi02']
  refine ⟨rfl, ?_⟩
  congr 1
  rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_zero, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (2 : ℕ) - (0 : ℕ)) = (3 : ℤ) from rfl,
    show ((1 : ℤ) + (3 : ℕ) - (1 : ℕ)) = (3 : ℤ) from rfl]

/-- Disproof of all three literal readings of `cimart.tex:1018-1024` (`coro7` bullet 3,
$\mathrm{S}_n$): `{}_0\phi_2(-; x z, 0; q, y z)`, `{}_1\phi_2(0; x z, 0; q, y z)`, and
`{}_1\phi_2(0; x z, 0; q, q y z)`, at $(x, y, z, q) = (0, 1, 1/2, 1/2)$. -/
theorem coro7_stieltjesWigert_cimart_false :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) * homogStieltjesWigert 0 1 (1 / 2) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) (1 / 2) *
        QCalculus.basicHypergeom ![] ![0 * (1 / 2), 0] (1 / 2) (1 * (1 / 2)) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) * homogStieltjesWigert 0 1 (1 / 2) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) (1 / 2) *
        QCalculus.basicHypergeom ![0] ![0 * (1 / 2), 0] (1 / 2) (1 * (1 / 2)) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) * homogStieltjesWigert 0 1 (1 / 2) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) ≠
      TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) (1 / 2) *
        QCalculus.basicHypergeom ![0] ![0 * (1 / 2), 0] (1 / 2) ((1 / 2) * 1 * (1 / 2)) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hL : (∑' n : ℕ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) *
        homogStieltjesWigert 0 1 (1 / 2) n *
        ((1 / 2 : ℝ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n)) =
      QCalculus.basicHypergeom ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) := by
    have hc := (coro7_stieltjesWigert (0 : ℝ) 1 (1 / 2) hq (fun _ ↦ by simp)).1
    simpa only [zero_mul, TauCeti.qPochhammerInf_zero_left, one_mul,
      show (1 / 2 : ℝ) * 1 * (1 / 2) = 1 / 4 by norm_num] using hc
  have hb2 : ∀ j : Fin 2, ∀ k : ℕ, ![(0 : ℝ), 0] j * (1 / 2 : ℝ) ^ k ≠ 1 := fun j _ ↦ by
    fin_cases j <;> simp
  have hterm02 : ∀ (z : ℝ) (k : ℕ),
      QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) z k =
        (-1 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (3 * k.choose 2) * z ^ k /
          TauCeti.qPochhammer (1 / 2) (1 / 2) k) := fun z k ↦ by
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (2 : ℕ) - (0 : ℕ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [mul_pow, neg_one_pow_three, ← pow_mul, mul_comm _ 3]
    ring
  have h14_step : ∀ {n : ℕ}, 1 ≤ n →
      (1 / 2 : ℝ) ^ (3 * (n + 1).choose 2) * (1 / 4 : ℝ) ^ (n + 1) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (n + 1) ≤
        (1 / 2 : ℝ) ^ (3 * n.choose 2) * (1 / 4 : ℝ) ^ n /
          TauCeti.qPochhammer (1 / 2) (1 / 2) n := fun {n} hn ↦ by
    refine half_choose_step (c := 3) (by norm_num) ?_
    have hp1 : (1 / 2 : ℝ) ^ (3 * n) ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 3 ≤ 3 * n by omega)).trans_eq (by norm_num)
    have hp2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 2 ≤ n + 1 by omega)).trans_eq (by norm_num)
    rw [div_le_one (by linarith)]; linarith
  have h12_step : ∀ {n : ℕ}, 2 ≤ n →
      (1 / 2 : ℝ) ^ (3 * (n + 1).choose 2) * (1 / 2 : ℝ) ^ (n + 1) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (n + 1) ≤
        (1 / 2 : ℝ) ^ (3 * n.choose 2) * (1 / 2 : ℝ) ^ n /
          TauCeti.qPochhammer (1 / 2) (1 / 2) n := fun {n} hn ↦ by
    refine half_choose_step (c := 3) (by norm_num) ?_
    have hp1 : (1 / 2 : ℝ) ^ (3 * n) ≤ 1 / 64 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 6 ≤ 3 * n by omega)).trans_eq (by norm_num)
    have hp2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 3 ≤ n + 1 by omega)).trans_eq (by norm_num)
    rw [div_le_one (by linarith)]; linarith
  have hev_neg : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m) = 1 :=
    fun m ↦ by rw [pow_mul, neg_one_sq, one_pow]
  have hod_neg : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m + 1) = -1 :=
    fun m ↦ by rw [pow_succ, hev_neg, one_mul]
  have hhs14 := QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 2) (by omega) ![] hq hb2
    (1 / 4 : ℝ)
  have hhs12 := QCalculus.summable_basicHypergeomTerm_of_le (r := 0) (s := 2) (by omega) ![] hq hb2
    (1 / 2 : ℝ)
  have hL_gt : (1 / 2 : ℝ) < QCalculus.basicHypergeom ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) := by
    rw [QCalculus.basicHypergeom_def]
    have hp : ∀ m : ℕ, 0 ≤
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) (2 * m + 2) +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) (2 * m + 3) := fun m ↦ by
      rw [hterm02, hterm02, show 2 * m + 2 = 2 * (m + 1) by omega,
        show 2 * m + 3 = 2 * (m + 1) + 1 by omega, hev_neg (m + 1), hod_neg (m + 1)]
      simp only [one_mul, neg_one_mul]
      linarith [h14_step (n := 2 * (m + 1)) (by omega)]
    have h0 : 0 < QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 2 +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 3 := by
      rw [hterm02, hterm02]; simp [TauCeti.qPochhammer_succ]; norm_num
    have hlt := lt_tsum_alternating_pair_two hhs14 hp h0
    have hval : QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 0 +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 1 = 1 / 2 := by
      rw [hterm02, hterm02]; simp [TauCeti.qPochhammer_one]; norm_num
    linarith
  have hL_le : QCalculus.basicHypergeom ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) ≤ 25 / 48 := by
    rw [QCalculus.basicHypergeom_def]
    have hp : ∀ m : ℕ,
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) (2 * m + 3) +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) (2 * m + 4) ≤ 0 := fun m ↦ by
      have he2 : (-1 : ℝ) ^ (2 * (m + 1) + 1 + 1) = 1 := by
        rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by omega, hev_neg]
      rw [hterm02, hterm02, show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
        show 2 * m + 4 = 2 * (m + 1) + 1 + 1 by omega, hod_neg (m + 1), he2]
      simp only [one_mul, neg_one_mul]
      linarith [h14_step (n := 2 * (m + 1) + 1) (by omega)]
    have hle := tsum_alternating_pair_two_le hhs14 hp
    have hval : QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 0 +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 1 +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 4) 2 = 25 / 48 := by
      rw [hterm02, hterm02, hterm02]; simp [TauCeti.qPochhammer_succ]; norm_num
    linarith
  have hR1_le : QCalculus.basicHypergeom ![] ![(0 : ℝ), 0] (1 / 2) (1 / 2) ≤ 1 / 12 := by
    rw [QCalculus.basicHypergeom_def]
    have hp : ∀ m : ℕ,
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 2) (2 * m + 3) +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 2) (2 * m + 4) ≤ 0 := fun m ↦ by
      have he2 : (-1 : ℝ) ^ (2 * (m + 1) + 1 + 1) = 1 := by
        rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 2) by omega, hev_neg]
      rw [hterm02, hterm02, show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
        show 2 * m + 4 = 2 * (m + 1) + 1 + 1 by omega, hod_neg (m + 1), he2]
      simp only [one_mul, neg_one_mul]
      linarith [h12_step (n := 2 * (m + 1) + 1) (by omega)]
    have hle := tsum_alternating_pair_two_le hhs12 hp
    have hval : QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 2) 0 +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 2) 1 +
        QCalculus.basicHypergeomTerm ![] ![(0 : ℝ), 0] (1 / 2) (1 / 2) 2 = 1 / 12 := by
      rw [hterm02, hterm02, hterm02]; simp [TauCeti.qPochhammer_succ]; norm_num
    linarith
  have h12_ge : ∀ {z : ℝ}, 0 ≤ z →
      (1 : ℝ) ≤ QCalculus.basicHypergeom ![0] ![(0 : ℝ), 0] (1 / 2) z := fun {z} hz ↦ by
    have hs := QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 2) (by omega)
      ![0] hq hb2 z
    rw [QCalculus.basicHypergeom_def]
    have hnn : ∀ k : ℕ, 0 ≤ QCalculus.basicHypergeomTerm ![0] ![(0 : ℝ), 0] (1 / 2) z k := by
      intro k
      rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
        show ((1 : ℤ) + (2 : ℕ) - (1 : ℕ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        neg_one_mul_pow_choose_two_sq]
      have hqp := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num) k
      positivity
    have hsum := hs.sum_le_tsum (Finset.range 1) fun k _ ↦ hnn k
    simpa only [Finset.sum_range_one, QCalculus.basicHypergeomTerm_zero] using hsum
  rw [hL]
  simp only [zero_mul, one_mul, TauCeti.qPochhammerInf_zero_left]
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith [h12_ge (z := (1 / 2 : ℝ)) (by norm_num)]
  · linarith [h12_ge (z := (1 / 4 : ℝ)) (by norm_num)]

/-- Bullet 4 of `coro7` (`cimart.tex:1026-1035`, algebraic square-root form): alternating
generating function of `deformedHomogPoly x y sqq q` with `sqq ^ 2 = q` and `sxz ^ 2 = x * z`. -/
theorem coro7_extonPoly_of_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (x y z : 𝕜)
    {q sqq sxz : 𝕜} (hsq : sqq ^ 2 = q) (hsxz : sxz ^ 2 = x * z) (hq : ‖q‖ < 1)
    (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * deformedHomogPoly x y sqq q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * z) q *
        QCalculus.basicHypergeom ![0] ![sxz, -sxz, -sqq] sqq (y * z) := by
  have hsq_lt : ‖sqq‖ < 1 := norm_sq_lt_one_imp_norm_lt_one hsq hq
  have hsqq : ‖sqq * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt hsq_lt
  rw [coro7 x y sqq z hq (Or.inl hsqq) hxz, deformedPhi11_zero_sq_eq_phi13' hsq hsxz]

/-- Bullet 4 of `coro7` (`cimart.tex:1026-1035`): alternating generating function of the Exton
polynomials $\mathrm{E}_n(x, y; q)$ over $\mathbb{C}$. -/
theorem coro7_extonPoly (x y z : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    let sqq : ℂ := q ^ (1 / 2 : ℂ)
    let sxz : ℂ := (x * z) ^ (1 / 2 : ℂ)
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * extonPoly x y q n *
        (z ^ n / TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf (x * z) q *
        QCalculus.basicHypergeom ![0] ![sxz, -sxz, -sqq] sqq (y * z) := by
  have hex : ∀ n : ℕ, extonPoly x y q n = deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q n :=
    fun n ↦ by rw [extonPoly_def, deformedHomogPoly_def]
  simp_rw [hex]
  exact coro7_extonPoly_of_sq x y z (cpow_half_sq' q) (cpow_half_sq' (x * z)) hq hxz

end Coro7Alternating

end Papers.arxiv_2409_06878
